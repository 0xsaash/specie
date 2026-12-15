use crate::{C,D,NHO};
use p3_koala_bear::KoalaBear as F;
use p3_uni_stark::{Entry,SymbolicExpression as E,get_symbolic_constraints};
use plonky2::iop::target::Target;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use std::collections::HashMap;
use specie_prover::air::work24;
type B=CircuitBuilder<F,D,NHO>;
pub struct WorkTargets { pub row:Vec<Target>, pub statement:Vec<Target> }
impl WorkTargets {
    pub fn statement(&self)-> &[Target] { &self.statement }
}
pub fn direct(b:&mut B)->WorkTargets {
    let row=b.add_virtual_targets(work24::WIDTH);
    let statement=b.add_virtual_targets(work24::NUM_PIS);
    let equations=get_symbolic_constraints::<F,work24::Work24Air>(&work24::Work24Air,0,work24::NUM_PIS);
    assert_eq!(equations.len(),2740);
    let mut memo=HashMap::new();
    for e in &equations { let t=emit(b,e,&row,&statement,&mut memo); b.assert_zero(t); }
    WorkTargets{row,statement}
}
fn emit(b:&mut B,e:&E<F>,row:&[Target],pis:&[Target],memo:&mut HashMap<usize,Target>)->Target{
    let key=e as *const _ as usize;
    if let Some(&v)=memo.get(&key){return v;}
    let out=match e {
        E::Variable(v)=>match v.entry {Entry::Main{offset:0}=>row[v.index],Entry::Public=>pis[v.index],_=>panic!("unexpected work input")},
        E::Constant(c)=>b.constant(*c),
        E::Add{x,y,..}=>{let a=emit(b,x,row,pis,memo);let c=emit(b,y,row,pis,memo);b.add(a,c)},
        E::Sub{x,y,..}=>{let a=emit(b,x,row,pis,memo);let c=emit(b,y,row,pis,memo);b.sub(a,c)},
        E::Mul{x,y,..}=>{let a=emit(b,x,row,pis,memo);let c=emit(b,y,row,pis,memo);b.mul(a,c)},
        E::Neg{x,..}=>{let v=emit(b,x,row,pis,memo);let z=b.zero();b.sub(z,v)},
        _=>panic!("unexpected selector in work AIR")
    };memo.insert(key,out);out
}
