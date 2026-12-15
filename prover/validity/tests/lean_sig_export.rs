//! Exports production's wire-signature verification vectors to formal/kat/sig_vectors.json.
//! The Lean evaluator in formal/kat/SigEval.lean must agree with these values, which come from the
//! production functions that together make up xmss_sig::verify, on one really-signed authorization
//! plus six malformed variants.
//! Each variant exports the root production actually computes for it, so the Lean side is checked to
//! track production on failing inputs too and to differ from the owner, showing why it was rejected.
//! The four domain constants are exported as well, so the Lean literals are compared mechanically.

use p3_field::{AbstractField, PrimeField32};
use specie_prover::air::block_wots24::xmss_root_from_leaf;
use specie_prover::digest_w24::{self, MSG_WORDS};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::wots_w24::{self, CHAINS, KP as WKP};
use specie_prover::xmss_w24::{self, H, KP as XKP};
use specie_prover::{tx_wire, xmss_sig};

struct Sm(u64);
impl Sm {
    fn u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) as u32
    }
    fn word(&mut self) -> Word12 {
        core::array::from_fn(|_| F::new(self.u32() % 2_130_706_433))
    }
}

fn wh(x: &Word12) -> String {
    x.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
}
fn whs(xs: &[Word12]) -> String {
    xs.iter().map(|x| format!("\"{}\"", wh(x))).collect::<Vec<_>>().join(", ")
}
fn fs(xs: &[F]) -> String {
    xs.iter().map(|k| k.as_canonical_u32().to_string()).collect::<Vec<_>>().join(", ")
}

fn production_root(
    c: &Consts24,
    seed: &Word12,
    sigma: &[Word12; CHAINS],
    kp: &wots_w24::KpSeed,
    leaf_index: u32,
    kpx: &xmss_w24::KpSeed,
    auth: &[Word12],
) -> (Word12, Word12, [u32; CHAINS]) {
    let digits = digest_w24::message_digits(c, seed);
    let ends: [Word12; CHAINS] =
        core::array::from_fn(|i| wots_w24::chain(c, &sigma[i], kp, i as u32, digits[i], wots_w24::L as u32));
    let leaf = wots_w24::compress_pk(c, &ends, kp);
    let root = xmss_root_from_leaf(c, &leaf, leaf_index, kpx, auth);
    (leaf, root, digits)
}

#[test]
fn export_signature_verification_vectors() {
    let c = Consts24::frozen();
    let mut r = Sm(0x5169_0002);

    let tx = tx_wire::worked_example();
    let seed = tx_wire::dig(&c, &tx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("dig(worked_example, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0))");
    let digits = digest_w24::message_digits(&c, &seed);

    let sk_seed = r.word();
    let kpx: xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32() % 2_130_706_433));
    let leaf_index: u32 = 0xA5A5 & ((1u32 << H) - 1);
    let auth: Vec<Word12> = (0..H).map(|_| r.word()).collect();
    let real = xmss_sig::sign(&c, &sk_seed, &kpx, leaf_index, &seed, &auth);
    let sigma = real.wots.sigma;
    let kp = real.wots.kp;

    let leaf0 = xmss_sig::leaf_of(&c, &seed, &real);
    let owner = xmss_root_from_leaf(&c, &leaf0, leaf_index, &kpx, &auth);
    assert!(xmss_sig::verify(&c, &owner, &seed, &real), "the fixture must verify under production");

    let (leaf, root, digs) = production_root(&c, &seed, &sigma, &kp, leaf_index, &kpx, &auth);
    assert_eq!(digs, digits, "the digit vector is the one the verifier derives");
    assert_eq!(leaf, leaf0, "layer 1 recovers the tree LEAF = the WOTS public key");
    assert_eq!(root, owner, "layer 2 folds that leaf to the coin's owner");

    let blob = xmss_sig::serialize(&real);
    assert_eq!(blob.len(), xmss_sig::XMSS_SIG_BYTES, "the canonical wire blob is XMSS_SIG_BYTES");
    let decoded = xmss_sig::deserialize(&blob).expect("the fixture's blob must parse");
    let mut field_cmp = 0usize;
    for i in 0..CHAINS {
        assert_eq!(decoded.wots.sigma[i], sigma[i], "sigma[{i}] survived the round trip");
        field_cmp += 1;
    }
    assert_eq!(decoded.wots.kp, kp, "the WOTS key-pair seed survived the round trip");
    assert_eq!(decoded.auth.len(), H, "the decoded auth path has exactly H siblings");
    for k in 0..H {
        assert_eq!(decoded.auth[k], auth[k], "auth[{k}] survived the round trip");
        field_cmp += 1;
    }
    assert_eq!(decoded.leaf_index, leaf_index, "the leaf index survived the round trip");
    assert_eq!(decoded.kp_tree, kpx, "the tree key-pair seed survived the round trip");
    field_cmp += 3;
    let decoded_equals_signed = decoded == real;
    let reserialized_identical = xmss_sig::serialize(&decoded) == blob;
    let decoded_verifies = xmss_sig::verify(&c, &owner, &seed, &decoded);
    assert!(decoded_equals_signed, "no field outside the ones compared above may differ either");
    assert!(reserialized_identical, "re-serializing the decoded signature must be byte-identical");
    assert!(decoded_verifies, "the DECODED signature must verify");

    let sigma = decoded.wots.sigma;
    let kp = decoded.wots.kp;
    let kpx = decoded.kp_tree;
    let leaf_index = decoded.leaf_index;
    let auth = decoded.auth.clone();
    let (leaf, root, _) = production_root(&c, &seed, &sigma, &kp, leaf_index, &kpx, &auth);
    assert_eq!(root, owner, "the decoded signature folds to the same owner");

    let words = digest_w24::expand_seed_to_message(&c, &seed);

    let mut variants: Vec<String> = Vec::new();
    let mut push = |name: &str,
                    what: &str,
                    sigma2: &[Word12; CHAINS],
                    sigma_delta: Option<usize>,
                    kp2: &wots_w24::KpSeed,
                    li: u32,
                    kpx2: &xmss_w24::KpSeed,
                    auth2: &[Word12],
                    seed2: &Word12| {
        let (l2, r2, d2) = production_root(&c, seed2, sigma2, kp2, li, kpx2, auth2);
        let sg = xmss_sig::XmssSignature {
            wots: wots_w24::Signature { sigma: *sigma2, kp: *kp2 },
            auth: auth2.to_vec(),
            leaf_index: li,
            kp_tree: *kpx2,
        };
        let ok = xmss_sig::verify(&c, &owner, seed2, &sg);
        assert!(!ok, "variant {name} must NOT verify against the real owner");
        assert_ne!(r2, owner, "variant {name} must compute a DIFFERENT root");
        let sd = match sigma_delta {
            Some(i) => format!(", \"sigma_index\": {i}, \"sigma_word\": \"{}\"", wh(&sigma2[i])),
            None => String::new(),
        };
        let dd = d2.iter().zip(digits.iter()).position(|(a, b)| a != b);
        variants.push(format!(
            "{{ \"name\": \"{name}\", \"what\": \"{what}\", \"seed\": \"{}\", \"leaf_index\": {li},\n     \
\"kp\": [{}], \"kpx\": [{}],\n     \"auth\": [{}],\n     \
\"first_digit_diff\": {}{sd},\n     \"leaf\": \"{}\", \"root\": \"{}\", \"verify\": {ok} }}",
            wh(seed2),
            fs(kp2),
            fs(kpx2),
            whs(auth2),
            match dd { Some(i) => i.to_string(), None => "null".to_string() },
            wh(&l2),
            wh(&r2)
        ));
    };

    let mut s1 = sigma;
    s1[7][0] += F::one();
    push("sigma_tampered", "sigma[7] limb 0 incremented", &s1, Some(7), &kp, leaf_index, &kpx, &auth, &seed);
    push("leaf_index_flipped", "leaf_index low bit flipped", &sigma, None, &kp, leaf_index ^ 1, &kpx, &auth, &seed);
    let mut a3 = auth.clone();
    a3.swap(0, 1);
    push("auth_swapped", "auth[0] and auth[1] exchanged", &sigma, None, &kp, leaf_index, &kpx, &a3, &seed);
    let seed4 = tx_wire::dig(&c, &tx_wire::worked_example_5in3out(), specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("dig");
    push("other_seed", "a different transaction's dig", &sigma, None, &kp, leaf_index, &kpx, &auth, &seed4);
    let mut k5 = kp;
    k5[0] += F::one();
    push("wots_kp_tampered", "kp[0] incremented", &sigma, None, &k5, leaf_index, &kpx, &auth, &seed);
    let mut x6 = kpx;
    x6[0] += F::one();
    push("tree_kp_tampered", "kp_tree[0] incremented", &sigma, None, &kp, leaf_index, &x6, &auth, &seed);

    let mut bad_idx = blob.clone();
    let off = xmss_sig::WOTS_PREFIX_BYTES + xmss_sig::AUTH_BYTES;
    bad_idx[off..off + 4].copy_from_slice(&(1u32 << H).to_le_bytes());
    assert!(xmss_sig::deserialize(&bad_idx).is_none(), "leaf_index == 2^H must be rejected at parse");
    let mut bad_limb = blob.clone();
    bad_limb[0..4].copy_from_slice(&2_130_706_433u32.to_le_bytes());
    assert!(xmss_sig::deserialize(&bad_limb).is_none(), "a limb equal to p must be rejected at parse");
    let mut truncated = blob.clone();
    truncated.pop();
    assert!(xmss_sig::deserialize(&truncated).is_none(), "a short blob must be rejected at parse");

    let out = format!(
        "{{\n  \"_comment\": \"PRODUCTION wire-signature verification for the SigEval adapter. The valid case is a really-signed authorization whose owner is the XMSS root above the WOTS leaf; xmss_sig::verify accepts it. Each variant is a single-field deviation carrying the root PRODUCTION recomputes for it, so a rejection is checkable rather than asserted. Generated by prover/validity/tests/lean_sig_export.rs.\",\n  \
\"doms\": {{ \"DOM_DIGEST\": {dd}, \"DOM_CHAIN\": {dc}, \"DOM_PK\": {dp}, \"DOM_TREE\": {dt} }},\n  \
\"H\": {h}, \"CHAINS\": {ch}, \"WOTS_KP\": {wkp}, \"TREE_KP\": {xkp}, \"MSG_WORDS\": {mw},\n  \
\"wire\": {{ \"blob_bytes\": {bb}, \"decoded_fields_compared\": {fc}, \"decoded_equals_signed\": {de}, \"reserialized_identical\": {ri}, \"decoded_verifies\": {dv} }},\n  \
\"valid\": {{\n    \"seed\": \"{sd}\",\n    \"expansion_words\": [{ew}],\n    \"digits\": [{dg}],\n    \
\"sigma\": [{sg}],\n    \"kp\": [{kpj}], \"kpx\": [{kxj}],\n    \"leaf_index\": {li},\n    \"auth\": [{auj}],\n    \
\"leaf\": \"{lf}\", \"root\": \"{rt}\", \"verify\": true\n  }},\n  \"variants\": [\n    {vs}\n  ]\n}}\n",
        dd = digest_w24::DOM_DIGEST,
        dc = wots_w24::DOM_CHAIN,
        dp = wots_w24::DOM_PK,
        dt = xmss_w24::DOM_TREE,
        h = H,
        ch = CHAINS,
        wkp = WKP,
        xkp = XKP,
        mw = MSG_WORDS,
        bb = blob.len(),
        fc = field_cmp,
        de = decoded_equals_signed,
        ri = reserialized_identical,
        dv = decoded_verifies,
        sd = wh(&seed),
        ew = fs(&words),
        dg = digits.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "),
        sg = whs(&sigma),
        kpj = fs(&kp),
        kxj = fs(&kpx),
        li = leaf_index,
        auj = whs(&auth),
        lf = wh(&leaf),
        rt = wh(&root),
        vs = variants.join(",\n    "),
    );
    let dst = format!("{}/../../formal/kat/sig_vectors.json", env!("CARGO_MANIFEST_DIR"));
    std::fs::write(&dst, out).unwrap();
    println!("wrote {dst}");
}
