import Specie.Block.SecCols
import Specie.Gen.ExtractedFeeDeriv
import Specie.Machines.HbOf
import Specie.Machines.Lemmas

/-!
The fee-derivation gates (FeeDeriv.ogc0 .. ogc6) on the constructed trace.
They compute fee = floor(baseFee * vsize / 7527) as a base-2^8 schoolbook product with 18-bit
carries. Every witness bit is builder-defined from the base-fee limbs pub 90 / 91, the
transaction's input and output counts and its two version flags, so the gates are arithmetic
once those are in range: n_in, n_out <= 32, the flags are 0 or 1, and the base-fee limbs are
below 2^16 (baseFee < 2^32).
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.FeeSat

theorem col4842 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4842 fr pp pub r = Specie.Machines.ColBuilder.c4842 fr pp pub r := rfl

theorem col4843 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4843 fr pp pub r = Specie.Machines.ColBuilder.c4843 fr pp pub r := rfl

theorem col4844 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4844 fr pp pub r = Specie.Machines.ColBuilder.c4844 fr pp pub r := rfl

theorem col4845 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4845 fr pp pub r = Specie.Machines.ColBuilder.c4845 fr pp pub r := rfl

theorem col4846 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4846 fr pp pub r = Specie.Machines.ColBuilder.c4846 fr pp pub r := rfl

theorem col4847 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4847 fr pp pub r = Specie.Machines.ColBuilder.c4847 fr pp pub r := rfl

theorem col4848 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4848 fr pp pub r = Specie.Machines.ColBuilder.c4848 fr pp pub r := rfl

theorem col4849 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4849 fr pp pub r = Specie.Machines.ColBuilder.c4849 fr pp pub r := rfl

theorem col4850 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4850 fr pp pub r = Specie.Machines.ColBuilder.c4850 fr pp pub r := rfl

theorem col4851 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4851 fr pp pub r = Specie.Machines.ColBuilder.c4851 fr pp pub r := rfl

theorem col4852 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4852 fr pp pub r = Specie.Machines.ColBuilder.c4852 fr pp pub r := rfl

theorem col4853 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4853 fr pp pub r = Specie.Machines.ColBuilder.c4853 fr pp pub r := rfl

theorem col4854 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4854 fr pp pub r = Specie.Machines.ColBuilder.c4854 fr pp pub r := rfl

theorem col4855 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4855 fr pp pub r = Specie.Machines.ColBuilder.c4855 fr pp pub r := rfl

theorem col4856 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4856 fr pp pub r = Specie.Machines.ColBuilder.c4856 fr pp pub r := rfl

theorem col4857 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4857 fr pp pub r = Specie.Machines.ColBuilder.c4857 fr pp pub r := rfl

theorem col4858 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4858 fr pp pub r = Specie.Machines.ColBuilder.c4858 fr pp pub r := rfl

theorem col4859 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4859 fr pp pub r = Specie.Machines.ColBuilder.c4859 fr pp pub r := rfl

theorem col4860 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4860 fr pp pub r = Specie.Machines.ColBuilder.c4860 fr pp pub r := rfl

theorem col4861 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4861 fr pp pub r = Specie.Machines.ColBuilder.c4861 fr pp pub r := rfl

theorem col4862 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4862 fr pp pub r = Specie.Machines.ColBuilder.c4862 fr pp pub r := rfl

theorem col4863 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4863 fr pp pub r = Specie.Machines.ColBuilder.c4863 fr pp pub r := rfl

theorem col4864 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4864 fr pp pub r = Specie.Machines.ColBuilder.c4864 fr pp pub r := rfl

theorem col4865 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4865 fr pp pub r = Specie.Machines.ColBuilder.c4865 fr pp pub r := rfl

theorem col4866 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4866 fr pp pub r = Specie.Machines.ColBuilder.c4866 fr pp pub r := rfl

theorem col4867 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4867 fr pp pub r = Specie.Machines.ColBuilder.c4867 fr pp pub r := rfl

theorem col4868 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4868 fr pp pub r = Specie.Machines.ColBuilder.c4868 fr pp pub r := rfl

theorem col4869 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4869 fr pp pub r = Specie.Machines.ColBuilder.c4869 fr pp pub r := rfl

theorem col4870 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4870 fr pp pub r = Specie.Machines.ColBuilder.c4870 fr pp pub r := rfl

theorem col4871 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4871 fr pp pub r = Specie.Machines.ColBuilder.c4871 fr pp pub r := rfl

theorem col4872 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4872 fr pp pub r = Specie.Machines.ColBuilder.c4872 fr pp pub r := rfl

theorem col4873 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4873 fr pp pub r = Specie.Machines.ColBuilder.c4873 fr pp pub r := rfl

theorem col4874 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4874 fr pp pub r = Specie.Machines.ColBuilder.c4874 fr pp pub r := rfl

theorem col4875 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4875 fr pp pub r = Specie.Machines.ColBuilder.c4875 fr pp pub r := rfl

theorem col4876 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4876 fr pp pub r = Specie.Machines.ColBuilder.c4876 fr pp pub r := rfl

theorem col4877 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4877 fr pp pub r = Specie.Machines.ColBuilder.c4877 fr pp pub r := rfl

theorem col4878 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4878 fr pp pub r = Specie.Machines.ColBuilder.c4878 fr pp pub r := rfl

theorem col4879 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4879 fr pp pub r = Specie.Machines.ColBuilder.c4879 fr pp pub r := rfl

theorem col4880 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4880 fr pp pub r = Specie.Machines.ColBuilder.c4880 fr pp pub r := rfl

theorem col4881 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4881 fr pp pub r = Specie.Machines.ColBuilder.c4881 fr pp pub r := rfl

theorem col4882 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4882 fr pp pub r = Specie.Machines.ColBuilder.c4882 fr pp pub r := rfl

theorem col4883 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4883 fr pp pub r = Specie.Machines.ColBuilder.c4883 fr pp pub r := rfl

theorem col4884 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4884 fr pp pub r = Specie.Machines.ColBuilder.c4884 fr pp pub r := rfl

theorem col4885 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4885 fr pp pub r = Specie.Machines.ColBuilder.c4885 fr pp pub r := rfl

theorem col4886 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4886 fr pp pub r = Specie.Machines.ColBuilder.c4886 fr pp pub r := rfl

theorem col4887 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4887 fr pp pub r = Specie.Machines.ColBuilder.c4887 fr pp pub r := rfl

theorem col4888 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4888 fr pp pub r = Specie.Machines.ColBuilder.c4888 fr pp pub r := rfl

theorem col4889 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4889 fr pp pub r = Specie.Machines.ColBuilder.c4889 fr pp pub r := rfl

theorem col4890 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4890 fr pp pub r = Specie.Machines.ColBuilder.c4890 fr pp pub r := rfl

theorem col4891 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4891 fr pp pub r = Specie.Machines.ColBuilder.c4891 fr pp pub r := rfl

theorem col4892 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4892 fr pp pub r = Specie.Machines.ColBuilder.c4892 fr pp pub r := rfl

theorem col4893 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4893 fr pp pub r = Specie.Machines.ColBuilder.c4893 fr pp pub r := rfl

theorem col4894 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4894 fr pp pub r = Specie.Machines.ColBuilder.c4894 fr pp pub r := rfl

theorem col4895 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4895 fr pp pub r = Specie.Machines.ColBuilder.c4895 fr pp pub r := rfl

theorem col4896 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4896 fr pp pub r = Specie.Machines.ColBuilder.c4896 fr pp pub r := rfl

theorem col4897 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4897 fr pp pub r = Specie.Machines.ColBuilder.c4897 fr pp pub r := rfl

theorem col4898 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4898 fr pp pub r = Specie.Machines.ColBuilder.c4898 fr pp pub r := rfl

theorem col4899 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4899 fr pp pub r = Specie.Machines.ColBuilder.c4899 fr pp pub r := rfl

theorem col4900 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4900 fr pp pub r = Specie.Machines.ColBuilder.c4900 fr pp pub r := rfl

theorem col4901 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4901 fr pp pub r = Specie.Machines.ColBuilder.c4901 fr pp pub r := rfl

theorem col4902 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4902 fr pp pub r = Specie.Machines.ColBuilder.c4902 fr pp pub r := rfl

theorem col4903 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4903 fr pp pub r = Specie.Machines.ColBuilder.c4903 fr pp pub r := rfl

theorem col4904 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4904 fr pp pub r = Specie.Machines.ColBuilder.c4904 fr pp pub r := rfl

theorem col4905 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4905 fr pp pub r = Specie.Machines.ColBuilder.c4905 fr pp pub r := rfl

theorem col4906 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4906 fr pp pub r = Specie.Machines.ColBuilder.c4906 fr pp pub r := rfl

theorem col4907 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4907 fr pp pub r = Specie.Machines.ColBuilder.c4907 fr pp pub r := rfl

theorem col4908 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4908 fr pp pub r = Specie.Machines.ColBuilder.c4908 fr pp pub r := rfl

theorem col4909 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4909 fr pp pub r = Specie.Machines.ColBuilder.c4909 fr pp pub r := rfl

theorem col4910 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4910 fr pp pub r = Specie.Machines.ColBuilder.c4910 fr pp pub r := rfl

theorem col4911 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4911 fr pp pub r = Specie.Machines.ColBuilder.c4911 fr pp pub r := rfl

theorem col4912 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4912 fr pp pub r = Specie.Machines.ColBuilder.c4912 fr pp pub r := rfl

theorem col4913 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4913 fr pp pub r = Specie.Machines.ColBuilder.c4913 fr pp pub r := rfl

theorem col4914 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4914 fr pp pub r = Specie.Machines.ColBuilder.c4914 fr pp pub r := rfl

theorem col4915 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4915 fr pp pub r = Specie.Machines.ColBuilder.c4915 fr pp pub r := rfl

theorem col4916 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4916 fr pp pub r = Specie.Machines.ColBuilder.c4916 fr pp pub r := rfl

theorem col4917 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4917 fr pp pub r = Specie.Machines.ColBuilder.c4917 fr pp pub r := rfl

theorem col4918 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4918 fr pp pub r = Specie.Machines.ColBuilder.c4918 fr pp pub r := rfl

theorem col4919 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4919 fr pp pub r = Specie.Machines.ColBuilder.c4919 fr pp pub r := rfl

theorem col4920 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4920 fr pp pub r = Specie.Machines.ColBuilder.c4920 fr pp pub r := rfl

theorem col4921 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4921 fr pp pub r = Specie.Machines.ColBuilder.c4921 fr pp pub r := rfl

theorem col4922 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4922 fr pp pub r = Specie.Machines.ColBuilder.c4922 fr pp pub r := rfl

theorem col4923 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4923 fr pp pub r = Specie.Machines.ColBuilder.c4923 fr pp pub r := rfl

theorem col4924 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4924 fr pp pub r = Specie.Machines.ColBuilder.c4924 fr pp pub r := rfl

theorem col4925 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4925 fr pp pub r = Specie.Machines.ColBuilder.c4925 fr pp pub r := rfl

theorem col4926 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4926 fr pp pub r = Specie.Machines.ColBuilder.c4926 fr pp pub r := rfl

theorem col4927 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4927 fr pp pub r = Specie.Machines.ColBuilder.c4927 fr pp pub r := rfl

theorem col4928 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4928 fr pp pub r = Specie.Machines.ColBuilder.c4928 fr pp pub r := rfl

theorem col4929 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4929 fr pp pub r = Specie.Machines.ColBuilder.c4929 fr pp pub r := rfl

theorem col4930 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4930 fr pp pub r = Specie.Machines.ColBuilder.c4930 fr pp pub r := rfl

theorem col4931 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4931 fr pp pub r = Specie.Machines.ColBuilder.c4931 fr pp pub r := rfl

theorem col4932 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4932 fr pp pub r = Specie.Machines.ColBuilder.c4932 fr pp pub r := rfl

theorem col4933 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4933 fr pp pub r = Specie.Machines.ColBuilder.c4933 fr pp pub r := rfl

theorem col4934 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4934 fr pp pub r = Specie.Machines.ColBuilder.c4934 fr pp pub r := rfl

theorem col4935 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4935 fr pp pub r = Specie.Machines.ColBuilder.c4935 fr pp pub r := rfl

theorem col4936 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4936 fr pp pub r = Specie.Machines.ColBuilder.c4936 fr pp pub r := rfl

theorem col4937 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4937 fr pp pub r = Specie.Machines.ColBuilder.c4937 fr pp pub r := rfl

theorem col4938 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4938 fr pp pub r = Specie.Machines.ColBuilder.c4938 fr pp pub r := rfl

theorem col4939 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4939 fr pp pub r = Specie.Machines.ColBuilder.c4939 fr pp pub r := rfl

theorem col4940 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4940 fr pp pub r = Specie.Machines.ColBuilder.c4940 fr pp pub r := rfl

theorem col4941 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4941 fr pp pub r = Specie.Machines.ColBuilder.c4941 fr pp pub r := rfl

theorem col4942 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4942 fr pp pub r = Specie.Machines.ColBuilder.c4942 fr pp pub r := rfl

theorem col4943 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4943 fr pp pub r = Specie.Machines.ColBuilder.c4943 fr pp pub r := rfl

theorem col4944 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4944 fr pp pub r = Specie.Machines.ColBuilder.c4944 fr pp pub r := rfl

theorem col4945 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4945 fr pp pub r = Specie.Machines.ColBuilder.c4945 fr pp pub r := rfl

theorem col4946 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4946 fr pp pub r = Specie.Machines.ColBuilder.c4946 fr pp pub r := rfl

theorem col4947 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4947 fr pp pub r = Specie.Machines.ColBuilder.c4947 fr pp pub r := rfl

theorem col4948 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4948 fr pp pub r = Specie.Machines.ColBuilder.c4948 fr pp pub r := rfl

theorem col4949 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4949 fr pp pub r = Specie.Machines.ColBuilder.c4949 fr pp pub r := rfl

theorem col4950 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4950 fr pp pub r = Specie.Machines.ColBuilder.c4950 fr pp pub r := rfl

theorem col4951 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4951 fr pp pub r = Specie.Machines.ColBuilder.c4951 fr pp pub r := rfl

theorem col4952 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4952 fr pp pub r = Specie.Machines.ColBuilder.c4952 fr pp pub r := rfl

theorem col4953 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4953 fr pp pub r = Specie.Machines.ColBuilder.c4953 fr pp pub r := rfl

theorem col4954 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4954 fr pp pub r = Specie.Machines.ColBuilder.c4954 fr pp pub r := rfl

theorem col4955 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4955 fr pp pub r = Specie.Machines.ColBuilder.c4955 fr pp pub r := rfl

theorem col4956 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4956 fr pp pub r = Specie.Machines.ColBuilder.c4956 fr pp pub r := rfl

theorem col4957 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4957 fr pp pub r = Specie.Machines.ColBuilder.c4957 fr pp pub r := rfl

theorem col2658 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2658 fr pp pub r = Specie.Machines.ColBuilder.c2658 fr pp pub r := rfl

theorem col2659 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2659 fr pp pub r = Specie.Machines.ColBuilder.c2659 fr pp pub r := rfl

open Specie.Machines.ColBuilder (col)
open Specie.Machines.Lemmas

theorem col_unb4378 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4378 fr pp pub r = fr r 4378 := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

theorem col_unb4380 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4380 fr pp pub r = fr r 4380 := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

theorem pm (a b A B : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B) : 0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha hb, mul_le_mul hA hB hb (le_trans ha hA)⟩

theorem bits8 (v : Int) (h0 : 0 ≤ v) : 0 + v / 1 % 2 * 1 + v / 2 % 2 * 2 + v / 4 % 2 * 4 + v / 8 % 2 * 8 + v / 16 % 2 * 16 + v / 32 % 2 * 32 + v / 64 % 2 * 64 + v / 128 % 2 * 128 = v % 256 := by omega
theorem bits8' (v : Int) (h0 : 0 ≤ v) : 0 + (v / 256) / 1 % 2 * 1 + (v / 256) / 2 % 2 * 2 + (v / 256) / 4 % 2 * 4 + (v / 256) / 8 % 2 * 8 + (v / 256) / 16 % 2 * 16 + (v / 256) / 32 % 2 * 32 + (v / 256) / 64 % 2 * 64 + (v / 256) / 128 % 2 * 128 = v / 256 % 256 := by omega
theorem bits2' (v : Int) (h0 : 0 ≤ v) : 0 + (v / 65536) / 1 % 2 * 1 + (v / 65536) / 2 % 2 * 2 = v / 65536 % 4 := by omega
theorem bits13 (v : Int) (h0 : 0 ≤ v) (h1 : v < 8192) : 0 + v / 1 % 2 * 1 + v / 2 % 2 * 2 + v / 4 % 2 * 4 + v / 8 % 2 * 8 + v / 16 % 2 * 16 + v / 32 % 2 * 32 + v / 64 % 2 * 64 + v / 128 % 2 * 128 + v / 256 % 2 * 256 + v / 512 % 2 * 512 + v / 1024 % 2 * 1024 + v / 2048 % 2 * 2048 + v / 4096 % 2 * 4096 = v := by omega
theorem bits18 (v : Int) (h0 : 0 ≤ v) (h1 : v < 262144) : 0 + v / 1 % 2 * 1 + v / 2 % 2 * 2 + v / 4 % 2 * 4 + v / 8 % 2 * 8 + v / 16 % 2 * 16 + v / 32 % 2 * 32 + v / 64 % 2 * 64 + v / 128 % 2 * 128 + v / 256 % 2 * 256 + v / 512 % 2 * 512 + v / 1024 % 2 * 1024 + v / 2048 % 2 * 2048 + v / 4096 % 2 * 4096 + v / 8192 % 2 * 8192 + v / 16384 % 2 * 16384 + v / 32768 % 2 * 32768 + v / 65536 % 2 * 65536 + v / 131072 % 2 * 131072 = v := by omega

theorem fee_gates_sat {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hf : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hw : ∀ r, fr r 2963 = 1 → (0 ≤ Specie.Machines.ColBuilder.c4827 fr pp pub r ∧ Specie.Machines.ColBuilder.c4827 fr pp pub r ≤ 32)
      ∧ (0 ≤ Specie.Machines.ColBuilder.c4828 fr pp pub r ∧ Specie.Machines.ColBuilder.c4828 fr pp pub r ≤ 32)
      ∧ (fr r 4378 = 0 ∨ fr r 4378 = 1) ∧ (fr r 4380 = 0 ∨ fr r 4380 = 1)
      ∧ (pub 90 + 65536 * pub 91) * (19 + 156 * fr r 4378 + 200 * fr r 4380 + 7300 * Specie.Machines.ColBuilder.c4827 fr pp pub r + 104 * Specie.Machines.ColBuilder.c4828 fr pp pub r) / 7527 < 4294967296)
    (hP0 : 0 ≤ pub 90 ∧ pub 90 < 65536) (hP1 : 0 ≤ pub 91 ∧ pub 91 < 65536) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub)
      [Specie.Extracted.FeeDeriv.ogc0, Specie.Extracted.FeeDeriv.ogc1, Specie.Extracted.FeeDeriv.ogc2, Specie.Extracted.FeeDeriv.ogc3,
       Specie.Extracted.FeeDeriv.ogc4, Specie.Extracted.FeeDeriv.ogc5, Specie.Extracted.FeeDeriv.ogc6] := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro r hr
    have hf' := hf r
    have hw' := hw r
    simp only [Specie.Extracted.FeeDeriv.ogc0, mc, hP, col4842, col4843, col4844, col4845, col4846, col4847, col4848, col4849, col4850, col4851, col4852, col4853, col4854, col4855, col4856, col4857, col4858, col4859, col4860, col4861, col4862, col4863, col4864, col4865, col4866, col4867, col4868, col4869, col4870, col4871, col4872, col4873, col4874, col4875, col4876, col4877, col4878, col4879, col4880, col4881, col4882, col4883, col4884, col4885, col4886, col4887, col4888, col4889, col4890, col4891, col4892, col4893, col4894, col4895, col4896, col4897, col4898, col4899, col4900, col4901, col4902, col4903, col4904, col4905, col4906, col4907, col4908, col4909, col4910, col4911, col4912, col4913, col4914, col4915, col4916, col4917, col4918, col4919, col4920, col4921, col4922, col4923, col4924, col4925, col4926, col4927, col4928, col4929, col4930, col4931, col4932, col4933, col4934, col4935, col4936, col4937, col4938, col4939, col4940, col4941, col4942, col4943, col4944, col4945, col4946, col4947, col4948, col4949, col4950, col4951, col4952, col4953, col4954, col4955, col4956, col4957, col2658, col2659, col4827, col4828, Specie.Machines.HbOf.col_unb2963, col_unb4378, col_unb4380, Specie.Machines.ColBuilder.c4842, Specie.Machines.ColBuilder.c4843, Specie.Machines.ColBuilder.c4844, Specie.Machines.ColBuilder.c4845, Specie.Machines.ColBuilder.c4846, Specie.Machines.ColBuilder.c4847, Specie.Machines.ColBuilder.c4848, Specie.Machines.ColBuilder.c4849, Specie.Machines.ColBuilder.c4850, Specie.Machines.ColBuilder.c4851, Specie.Machines.ColBuilder.c4852, Specie.Machines.ColBuilder.c4853, Specie.Machines.ColBuilder.c4854, Specie.Machines.ColBuilder.c4855, Specie.Machines.ColBuilder.c4856, Specie.Machines.ColBuilder.c4857, Specie.Machines.ColBuilder.c4858, Specie.Machines.ColBuilder.c4859, Specie.Machines.ColBuilder.c4860, Specie.Machines.ColBuilder.c4861, Specie.Machines.ColBuilder.c4862, Specie.Machines.ColBuilder.c4863, Specie.Machines.ColBuilder.c4864, Specie.Machines.ColBuilder.c4865, Specie.Machines.ColBuilder.c4866, Specie.Machines.ColBuilder.c4867, Specie.Machines.ColBuilder.c4868, Specie.Machines.ColBuilder.c4869, Specie.Machines.ColBuilder.c4870, Specie.Machines.ColBuilder.c4871, Specie.Machines.ColBuilder.c4872, Specie.Machines.ColBuilder.c4873, Specie.Machines.ColBuilder.c4874, Specie.Machines.ColBuilder.c4875, Specie.Machines.ColBuilder.c4876, Specie.Machines.ColBuilder.c4877, Specie.Machines.ColBuilder.c4878, Specie.Machines.ColBuilder.c4879, Specie.Machines.ColBuilder.c4880, Specie.Machines.ColBuilder.c4881, Specie.Machines.ColBuilder.c4882, Specie.Machines.ColBuilder.c4883, Specie.Machines.ColBuilder.c4884, Specie.Machines.ColBuilder.c4885, Specie.Machines.ColBuilder.c4886, Specie.Machines.ColBuilder.c4887, Specie.Machines.ColBuilder.c4888, Specie.Machines.ColBuilder.c4889, Specie.Machines.ColBuilder.c4890, Specie.Machines.ColBuilder.c4891, Specie.Machines.ColBuilder.c4892, Specie.Machines.ColBuilder.c4893, Specie.Machines.ColBuilder.c4894, Specie.Machines.ColBuilder.c4895, Specie.Machines.ColBuilder.c4896, Specie.Machines.ColBuilder.c4897, Specie.Machines.ColBuilder.c4898, Specie.Machines.ColBuilder.c4899, Specie.Machines.ColBuilder.c4900, Specie.Machines.ColBuilder.c4901, Specie.Machines.ColBuilder.c4902, Specie.Machines.ColBuilder.c4903, Specie.Machines.ColBuilder.c4904, Specie.Machines.ColBuilder.c4905, Specie.Machines.ColBuilder.c4906, Specie.Machines.ColBuilder.c4907, Specie.Machines.ColBuilder.c4908, Specie.Machines.ColBuilder.c4909, Specie.Machines.ColBuilder.c4910, Specie.Machines.ColBuilder.c4911, Specie.Machines.ColBuilder.c4912, Specie.Machines.ColBuilder.c4913, Specie.Machines.ColBuilder.c4914, Specie.Machines.ColBuilder.c4915, Specie.Machines.ColBuilder.c4916, Specie.Machines.ColBuilder.c4917, Specie.Machines.ColBuilder.c4918, Specie.Machines.ColBuilder.c4919, Specie.Machines.ColBuilder.c4920, Specie.Machines.ColBuilder.c4921, Specie.Machines.ColBuilder.c4922, Specie.Machines.ColBuilder.c4923, Specie.Machines.ColBuilder.c4924, Specie.Machines.ColBuilder.c4925, Specie.Machines.ColBuilder.c4926, Specie.Machines.ColBuilder.c4927, Specie.Machines.ColBuilder.c4928, Specie.Machines.ColBuilder.c4929, Specie.Machines.ColBuilder.c4930, Specie.Machines.ColBuilder.c4931, Specie.Machines.ColBuilder.c4932, Specie.Machines.ColBuilder.c4933, Specie.Machines.ColBuilder.c4934, Specie.Machines.ColBuilder.c4935, Specie.Machines.ColBuilder.c4936, Specie.Machines.ColBuilder.c4937, Specie.Machines.ColBuilder.c4938, Specie.Machines.ColBuilder.c4939, Specie.Machines.ColBuilder.c4940, Specie.Machines.ColBuilder.c4941, Specie.Machines.ColBuilder.c4942, Specie.Machines.ColBuilder.c4943, Specie.Machines.ColBuilder.c4944, Specie.Machines.ColBuilder.c4945, Specie.Machines.ColBuilder.c4946, Specie.Machines.ColBuilder.c4947, Specie.Machines.ColBuilder.c4948, Specie.Machines.ColBuilder.c4949, Specie.Machines.ColBuilder.c4950, Specie.Machines.ColBuilder.c4951, Specie.Machines.ColBuilder.c4952, Specie.Machines.ColBuilder.c4953, Specie.Machines.ColBuilder.c4954, Specie.Machines.ColBuilder.c4955, Specie.Machines.ColBuilder.c4956, Specie.Machines.ColBuilder.c4957, Specie.Machines.ColBuilder.c2658, Specie.Machines.ColBuilder.c2659]
    generalize fr r 2963 = f at *
    generalize fr r 4378 = s1 at *
    generalize fr r 4380 = s2 at *
    generalize Specie.Machines.ColBuilder.c4827 fr pp pub r = n at *
    generalize Specie.Machines.ColBuilder.c4828 fr pp pub r = m at *
    generalize pub 90 = P0 at *
    generalize pub 91 = P1 at *
    rcases hf' with rfl | rfl
    · simp
    obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hs1, hs2, hfee⟩ := hw' rfl
    simp only [one_mul]
    obtain ⟨v, hv⟩ : ∃ v : Int, v = 19 + 156 * s1 + 200 * s2 + 7300 * n + 104 * m := ⟨_, rfl⟩
    try rw [← hv]
    have hv0 : 0 ≤ v := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    have hv1 : v < 262144 := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    obtain ⟨bf, hbf⟩ : ∃ bf : Int, bf = P0 + 65536 * P1 := ⟨_, rfl⟩
    try rw [← hbf]
    obtain ⟨FEE, hFEE⟩ : ∃ F : Int, F = bf * v / 7527 := ⟨_, rfl⟩
    try rw [← hFEE]
    rw [← hv, ← hbf, ← hFEE] at hfee
    obtain ⟨FR, hFR⟩ : ∃ F : Int, F = bf * v % 7527 := ⟨_, rfl⟩
    try rw [← hFR]
    have hE : bf * v = FEE * 7527 + FR := by rw [hFEE, hFR]; omega
    have hb0 : 0 ≤ bf := by omega
    have hb1 : bf ≤ 4294967295 := by omega
    have hbv : bf * v ≤ 4294967295 * 262143 := by nlinarith
    have hbv0 : 0 ≤ bf * v := mul_nonneg hb0 hv0
    have hFEE1 : FEE < 4294967296 := hfee
    have hFEE0 : 0 ≤ FEE := by omega
    have hFR0 : 0 ≤ FR := by omega
    have hFR1 : FR < 7527 := by omega
    have eb0 : bf % 65536 = P0 := by omega
    have eb1 : bf / 65536 = P1 := by omega
    try rw [eb0]
    try rw [eb1]
    obtain ⟨w0, hw0⟩ : ∃ w : Int, w = v % 256 := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w : Int, w = v / 256 % 256 := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w : Int, w = v / 65536 % 4 := ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ : ∃ w : Int, w = FEE % 65536 := ⟨_, rfl⟩
    obtain ⟨fh, hfh⟩ : ∃ w : Int, w = FEE / 65536 % 65536 := ⟨_, rfl⟩
    try rw [← hw0]
    try rw [← hw1]
    try rw [← hw2]
    try rw [← hfl]
    try rw [← hfh]
    have d1 : v / 256 / 256 = v / 65536 := by omega
    have ev : v = w0 + 256 * w1 + 65536 * w2 := by omega
    have eF : FEE = fl + 65536 * fh := by omega
    have p00 := pm P0 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p01 := pm P0 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p02 := pm P0 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have p10 := pm P1 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p11 := pm P1 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p12 := pm P1 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have hsum : (P0 * w0 - fl * 103 - FR) + 256 * (P0 * w1 - fl * 29) + 65536 * (P0 * w2 + P1 * w0 - fh * 103)
        + 16777216 * (P1 * w1 - fh * 29) + 4294967296 * (P1 * w2) = 0 := by
      have e1 : bf = P0 + 65536 * P1 := hbf
      rw [e1, ev, eF] at hE
      linear_combination hE
    try rw [bits8 v hv0, ← hw0]
    try rw [bits8' v hv0, ← hw1]
    try rw [bits2' v hv0, ← hw2]
    try rw [bits13 FR hFR0 (by omega)]
    try rw [bits13 (7526 - FR) (by omega) (by omega)]
    omega
  · intro r hr
    have hf' := hf r
    have hw' := hw r
    simp only [Specie.Extracted.FeeDeriv.ogc1, mc, hP, col4842, col4843, col4844, col4845, col4846, col4847, col4848, col4849, col4850, col4851, col4852, col4853, col4854, col4855, col4856, col4857, col4858, col4859, col4860, col4861, col4862, col4863, col4864, col4865, col4866, col4867, col4868, col4869, col4870, col4871, col4872, col4873, col4874, col4875, col4876, col4877, col4878, col4879, col4880, col4881, col4882, col4883, col4884, col4885, col4886, col4887, col4888, col4889, col4890, col4891, col4892, col4893, col4894, col4895, col4896, col4897, col4898, col4899, col4900, col4901, col4902, col4903, col4904, col4905, col4906, col4907, col4908, col4909, col4910, col4911, col4912, col4913, col4914, col4915, col4916, col4917, col4918, col4919, col4920, col4921, col4922, col4923, col4924, col4925, col4926, col4927, col4928, col4929, col4930, col4931, col4932, col4933, col4934, col4935, col4936, col4937, col4938, col4939, col4940, col4941, col4942, col4943, col4944, col4945, col4946, col4947, col4948, col4949, col4950, col4951, col4952, col4953, col4954, col4955, col4956, col4957, col2658, col2659, col4827, col4828, Specie.Machines.HbOf.col_unb2963, col_unb4378, col_unb4380, Specie.Machines.ColBuilder.c4842, Specie.Machines.ColBuilder.c4843, Specie.Machines.ColBuilder.c4844, Specie.Machines.ColBuilder.c4845, Specie.Machines.ColBuilder.c4846, Specie.Machines.ColBuilder.c4847, Specie.Machines.ColBuilder.c4848, Specie.Machines.ColBuilder.c4849, Specie.Machines.ColBuilder.c4850, Specie.Machines.ColBuilder.c4851, Specie.Machines.ColBuilder.c4852, Specie.Machines.ColBuilder.c4853, Specie.Machines.ColBuilder.c4854, Specie.Machines.ColBuilder.c4855, Specie.Machines.ColBuilder.c4856, Specie.Machines.ColBuilder.c4857, Specie.Machines.ColBuilder.c4858, Specie.Machines.ColBuilder.c4859, Specie.Machines.ColBuilder.c4860, Specie.Machines.ColBuilder.c4861, Specie.Machines.ColBuilder.c4862, Specie.Machines.ColBuilder.c4863, Specie.Machines.ColBuilder.c4864, Specie.Machines.ColBuilder.c4865, Specie.Machines.ColBuilder.c4866, Specie.Machines.ColBuilder.c4867, Specie.Machines.ColBuilder.c4868, Specie.Machines.ColBuilder.c4869, Specie.Machines.ColBuilder.c4870, Specie.Machines.ColBuilder.c4871, Specie.Machines.ColBuilder.c4872, Specie.Machines.ColBuilder.c4873, Specie.Machines.ColBuilder.c4874, Specie.Machines.ColBuilder.c4875, Specie.Machines.ColBuilder.c4876, Specie.Machines.ColBuilder.c4877, Specie.Machines.ColBuilder.c4878, Specie.Machines.ColBuilder.c4879, Specie.Machines.ColBuilder.c4880, Specie.Machines.ColBuilder.c4881, Specie.Machines.ColBuilder.c4882, Specie.Machines.ColBuilder.c4883, Specie.Machines.ColBuilder.c4884, Specie.Machines.ColBuilder.c4885, Specie.Machines.ColBuilder.c4886, Specie.Machines.ColBuilder.c4887, Specie.Machines.ColBuilder.c4888, Specie.Machines.ColBuilder.c4889, Specie.Machines.ColBuilder.c4890, Specie.Machines.ColBuilder.c4891, Specie.Machines.ColBuilder.c4892, Specie.Machines.ColBuilder.c4893, Specie.Machines.ColBuilder.c4894, Specie.Machines.ColBuilder.c4895, Specie.Machines.ColBuilder.c4896, Specie.Machines.ColBuilder.c4897, Specie.Machines.ColBuilder.c4898, Specie.Machines.ColBuilder.c4899, Specie.Machines.ColBuilder.c4900, Specie.Machines.ColBuilder.c4901, Specie.Machines.ColBuilder.c4902, Specie.Machines.ColBuilder.c4903, Specie.Machines.ColBuilder.c4904, Specie.Machines.ColBuilder.c4905, Specie.Machines.ColBuilder.c4906, Specie.Machines.ColBuilder.c4907, Specie.Machines.ColBuilder.c4908, Specie.Machines.ColBuilder.c4909, Specie.Machines.ColBuilder.c4910, Specie.Machines.ColBuilder.c4911, Specie.Machines.ColBuilder.c4912, Specie.Machines.ColBuilder.c4913, Specie.Machines.ColBuilder.c4914, Specie.Machines.ColBuilder.c4915, Specie.Machines.ColBuilder.c4916, Specie.Machines.ColBuilder.c4917, Specie.Machines.ColBuilder.c4918, Specie.Machines.ColBuilder.c4919, Specie.Machines.ColBuilder.c4920, Specie.Machines.ColBuilder.c4921, Specie.Machines.ColBuilder.c4922, Specie.Machines.ColBuilder.c4923, Specie.Machines.ColBuilder.c4924, Specie.Machines.ColBuilder.c4925, Specie.Machines.ColBuilder.c4926, Specie.Machines.ColBuilder.c4927, Specie.Machines.ColBuilder.c4928, Specie.Machines.ColBuilder.c4929, Specie.Machines.ColBuilder.c4930, Specie.Machines.ColBuilder.c4931, Specie.Machines.ColBuilder.c4932, Specie.Machines.ColBuilder.c4933, Specie.Machines.ColBuilder.c4934, Specie.Machines.ColBuilder.c4935, Specie.Machines.ColBuilder.c4936, Specie.Machines.ColBuilder.c4937, Specie.Machines.ColBuilder.c4938, Specie.Machines.ColBuilder.c4939, Specie.Machines.ColBuilder.c4940, Specie.Machines.ColBuilder.c4941, Specie.Machines.ColBuilder.c4942, Specie.Machines.ColBuilder.c4943, Specie.Machines.ColBuilder.c4944, Specie.Machines.ColBuilder.c4945, Specie.Machines.ColBuilder.c4946, Specie.Machines.ColBuilder.c4947, Specie.Machines.ColBuilder.c4948, Specie.Machines.ColBuilder.c4949, Specie.Machines.ColBuilder.c4950, Specie.Machines.ColBuilder.c4951, Specie.Machines.ColBuilder.c4952, Specie.Machines.ColBuilder.c4953, Specie.Machines.ColBuilder.c4954, Specie.Machines.ColBuilder.c4955, Specie.Machines.ColBuilder.c4956, Specie.Machines.ColBuilder.c4957, Specie.Machines.ColBuilder.c2658, Specie.Machines.ColBuilder.c2659]
    generalize fr r 2963 = f at *
    generalize fr r 4378 = s1 at *
    generalize fr r 4380 = s2 at *
    generalize Specie.Machines.ColBuilder.c4827 fr pp pub r = n at *
    generalize Specie.Machines.ColBuilder.c4828 fr pp pub r = m at *
    generalize pub 90 = P0 at *
    generalize pub 91 = P1 at *
    rcases hf' with rfl | rfl
    · simp
    obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hs1, hs2, hfee⟩ := hw' rfl
    simp only [one_mul]
    obtain ⟨v, hv⟩ : ∃ v : Int, v = 19 + 156 * s1 + 200 * s2 + 7300 * n + 104 * m := ⟨_, rfl⟩
    try rw [← hv]
    have hv0 : 0 ≤ v := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    have hv1 : v < 262144 := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    obtain ⟨bf, hbf⟩ : ∃ bf : Int, bf = P0 + 65536 * P1 := ⟨_, rfl⟩
    try rw [← hbf]
    obtain ⟨FEE, hFEE⟩ : ∃ F : Int, F = bf * v / 7527 := ⟨_, rfl⟩
    try rw [← hFEE]
    rw [← hv, ← hbf, ← hFEE] at hfee
    obtain ⟨FR, hFR⟩ : ∃ F : Int, F = bf * v % 7527 := ⟨_, rfl⟩
    try rw [← hFR]
    have hE : bf * v = FEE * 7527 + FR := by rw [hFEE, hFR]; omega
    have hb0 : 0 ≤ bf := by omega
    have hb1 : bf ≤ 4294967295 := by omega
    have hbv : bf * v ≤ 4294967295 * 262143 := by nlinarith
    have hbv0 : 0 ≤ bf * v := mul_nonneg hb0 hv0
    have hFEE1 : FEE < 4294967296 := hfee
    have hFEE0 : 0 ≤ FEE := by omega
    have hFR0 : 0 ≤ FR := by omega
    have hFR1 : FR < 7527 := by omega
    have eb0 : bf % 65536 = P0 := by omega
    have eb1 : bf / 65536 = P1 := by omega
    try rw [eb0]
    try rw [eb1]
    obtain ⟨w0, hw0⟩ : ∃ w : Int, w = v % 256 := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w : Int, w = v / 256 % 256 := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w : Int, w = v / 65536 % 4 := ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ : ∃ w : Int, w = FEE % 65536 := ⟨_, rfl⟩
    obtain ⟨fh, hfh⟩ : ∃ w : Int, w = FEE / 65536 % 65536 := ⟨_, rfl⟩
    try rw [← hw0]
    try rw [← hw1]
    try rw [← hw2]
    try rw [← hfl]
    try rw [← hfh]
    have d1 : v / 256 / 256 = v / 65536 := by omega
    have ev : v = w0 + 256 * w1 + 65536 * w2 := by omega
    have eF : FEE = fl + 65536 * fh := by omega
    have p00 := pm P0 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p01 := pm P0 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p02 := pm P0 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have p10 := pm P1 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p11 := pm P1 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p12 := pm P1 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have hsum : (P0 * w0 - fl * 103 - FR) + 256 * (P0 * w1 - fl * 29) + 65536 * (P0 * w2 + P1 * w0 - fh * 103)
        + 16777216 * (P1 * w1 - fh * 29) + 4294967296 * (P1 * w2) = 0 := by
      have e1 : bf = P0 + 65536 * P1 := hbf
      rw [e1, ev, eF] at hE
      linear_combination hE
    try rw [bits8 v hv0, ← hw0]
    try rw [bits8' v hv0, ← hw1]
    try rw [bits2' v hv0, ← hw2]
    try rw [bits13 FR hFR0 (by omega)]
    try rw [bits13 (7526 - FR) (by omega) (by omega)]
    omega
  · intro r hr
    have hf' := hf r
    have hw' := hw r
    simp only [Specie.Extracted.FeeDeriv.ogc2, mc, hP, col4842, col4843, col4844, col4845, col4846, col4847, col4848, col4849, col4850, col4851, col4852, col4853, col4854, col4855, col4856, col4857, col4858, col4859, col4860, col4861, col4862, col4863, col4864, col4865, col4866, col4867, col4868, col4869, col4870, col4871, col4872, col4873, col4874, col4875, col4876, col4877, col4878, col4879, col4880, col4881, col4882, col4883, col4884, col4885, col4886, col4887, col4888, col4889, col4890, col4891, col4892, col4893, col4894, col4895, col4896, col4897, col4898, col4899, col4900, col4901, col4902, col4903, col4904, col4905, col4906, col4907, col4908, col4909, col4910, col4911, col4912, col4913, col4914, col4915, col4916, col4917, col4918, col4919, col4920, col4921, col4922, col4923, col4924, col4925, col4926, col4927, col4928, col4929, col4930, col4931, col4932, col4933, col4934, col4935, col4936, col4937, col4938, col4939, col4940, col4941, col4942, col4943, col4944, col4945, col4946, col4947, col4948, col4949, col4950, col4951, col4952, col4953, col4954, col4955, col4956, col4957, col2658, col2659, col4827, col4828, Specie.Machines.HbOf.col_unb2963, col_unb4378, col_unb4380, Specie.Machines.ColBuilder.c4842, Specie.Machines.ColBuilder.c4843, Specie.Machines.ColBuilder.c4844, Specie.Machines.ColBuilder.c4845, Specie.Machines.ColBuilder.c4846, Specie.Machines.ColBuilder.c4847, Specie.Machines.ColBuilder.c4848, Specie.Machines.ColBuilder.c4849, Specie.Machines.ColBuilder.c4850, Specie.Machines.ColBuilder.c4851, Specie.Machines.ColBuilder.c4852, Specie.Machines.ColBuilder.c4853, Specie.Machines.ColBuilder.c4854, Specie.Machines.ColBuilder.c4855, Specie.Machines.ColBuilder.c4856, Specie.Machines.ColBuilder.c4857, Specie.Machines.ColBuilder.c4858, Specie.Machines.ColBuilder.c4859, Specie.Machines.ColBuilder.c4860, Specie.Machines.ColBuilder.c4861, Specie.Machines.ColBuilder.c4862, Specie.Machines.ColBuilder.c4863, Specie.Machines.ColBuilder.c4864, Specie.Machines.ColBuilder.c4865, Specie.Machines.ColBuilder.c4866, Specie.Machines.ColBuilder.c4867, Specie.Machines.ColBuilder.c4868, Specie.Machines.ColBuilder.c4869, Specie.Machines.ColBuilder.c4870, Specie.Machines.ColBuilder.c4871, Specie.Machines.ColBuilder.c4872, Specie.Machines.ColBuilder.c4873, Specie.Machines.ColBuilder.c4874, Specie.Machines.ColBuilder.c4875, Specie.Machines.ColBuilder.c4876, Specie.Machines.ColBuilder.c4877, Specie.Machines.ColBuilder.c4878, Specie.Machines.ColBuilder.c4879, Specie.Machines.ColBuilder.c4880, Specie.Machines.ColBuilder.c4881, Specie.Machines.ColBuilder.c4882, Specie.Machines.ColBuilder.c4883, Specie.Machines.ColBuilder.c4884, Specie.Machines.ColBuilder.c4885, Specie.Machines.ColBuilder.c4886, Specie.Machines.ColBuilder.c4887, Specie.Machines.ColBuilder.c4888, Specie.Machines.ColBuilder.c4889, Specie.Machines.ColBuilder.c4890, Specie.Machines.ColBuilder.c4891, Specie.Machines.ColBuilder.c4892, Specie.Machines.ColBuilder.c4893, Specie.Machines.ColBuilder.c4894, Specie.Machines.ColBuilder.c4895, Specie.Machines.ColBuilder.c4896, Specie.Machines.ColBuilder.c4897, Specie.Machines.ColBuilder.c4898, Specie.Machines.ColBuilder.c4899, Specie.Machines.ColBuilder.c4900, Specie.Machines.ColBuilder.c4901, Specie.Machines.ColBuilder.c4902, Specie.Machines.ColBuilder.c4903, Specie.Machines.ColBuilder.c4904, Specie.Machines.ColBuilder.c4905, Specie.Machines.ColBuilder.c4906, Specie.Machines.ColBuilder.c4907, Specie.Machines.ColBuilder.c4908, Specie.Machines.ColBuilder.c4909, Specie.Machines.ColBuilder.c4910, Specie.Machines.ColBuilder.c4911, Specie.Machines.ColBuilder.c4912, Specie.Machines.ColBuilder.c4913, Specie.Machines.ColBuilder.c4914, Specie.Machines.ColBuilder.c4915, Specie.Machines.ColBuilder.c4916, Specie.Machines.ColBuilder.c4917, Specie.Machines.ColBuilder.c4918, Specie.Machines.ColBuilder.c4919, Specie.Machines.ColBuilder.c4920, Specie.Machines.ColBuilder.c4921, Specie.Machines.ColBuilder.c4922, Specie.Machines.ColBuilder.c4923, Specie.Machines.ColBuilder.c4924, Specie.Machines.ColBuilder.c4925, Specie.Machines.ColBuilder.c4926, Specie.Machines.ColBuilder.c4927, Specie.Machines.ColBuilder.c4928, Specie.Machines.ColBuilder.c4929, Specie.Machines.ColBuilder.c4930, Specie.Machines.ColBuilder.c4931, Specie.Machines.ColBuilder.c4932, Specie.Machines.ColBuilder.c4933, Specie.Machines.ColBuilder.c4934, Specie.Machines.ColBuilder.c4935, Specie.Machines.ColBuilder.c4936, Specie.Machines.ColBuilder.c4937, Specie.Machines.ColBuilder.c4938, Specie.Machines.ColBuilder.c4939, Specie.Machines.ColBuilder.c4940, Specie.Machines.ColBuilder.c4941, Specie.Machines.ColBuilder.c4942, Specie.Machines.ColBuilder.c4943, Specie.Machines.ColBuilder.c4944, Specie.Machines.ColBuilder.c4945, Specie.Machines.ColBuilder.c4946, Specie.Machines.ColBuilder.c4947, Specie.Machines.ColBuilder.c4948, Specie.Machines.ColBuilder.c4949, Specie.Machines.ColBuilder.c4950, Specie.Machines.ColBuilder.c4951, Specie.Machines.ColBuilder.c4952, Specie.Machines.ColBuilder.c4953, Specie.Machines.ColBuilder.c4954, Specie.Machines.ColBuilder.c4955, Specie.Machines.ColBuilder.c4956, Specie.Machines.ColBuilder.c4957, Specie.Machines.ColBuilder.c2658, Specie.Machines.ColBuilder.c2659]
    generalize fr r 2963 = f at *
    generalize fr r 4378 = s1 at *
    generalize fr r 4380 = s2 at *
    generalize Specie.Machines.ColBuilder.c4827 fr pp pub r = n at *
    generalize Specie.Machines.ColBuilder.c4828 fr pp pub r = m at *
    generalize pub 90 = P0 at *
    generalize pub 91 = P1 at *
    rcases hf' with rfl | rfl
    · simp
    obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hs1, hs2, hfee⟩ := hw' rfl
    simp only [one_mul]
    obtain ⟨v, hv⟩ : ∃ v : Int, v = 19 + 156 * s1 + 200 * s2 + 7300 * n + 104 * m := ⟨_, rfl⟩
    try rw [← hv]
    have hv0 : 0 ≤ v := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    have hv1 : v < 262144 := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    obtain ⟨bf, hbf⟩ : ∃ bf : Int, bf = P0 + 65536 * P1 := ⟨_, rfl⟩
    try rw [← hbf]
    obtain ⟨FEE, hFEE⟩ : ∃ F : Int, F = bf * v / 7527 := ⟨_, rfl⟩
    try rw [← hFEE]
    rw [← hv, ← hbf, ← hFEE] at hfee
    obtain ⟨FR, hFR⟩ : ∃ F : Int, F = bf * v % 7527 := ⟨_, rfl⟩
    try rw [← hFR]
    have hE : bf * v = FEE * 7527 + FR := by rw [hFEE, hFR]; omega
    have hb0 : 0 ≤ bf := by omega
    have hb1 : bf ≤ 4294967295 := by omega
    have hbv : bf * v ≤ 4294967295 * 262143 := by nlinarith
    have hbv0 : 0 ≤ bf * v := mul_nonneg hb0 hv0
    have hFEE1 : FEE < 4294967296 := hfee
    have hFEE0 : 0 ≤ FEE := by omega
    have hFR0 : 0 ≤ FR := by omega
    have hFR1 : FR < 7527 := by omega
    have eb0 : bf % 65536 = P0 := by omega
    have eb1 : bf / 65536 = P1 := by omega
    try rw [eb0]
    try rw [eb1]
    obtain ⟨w0, hw0⟩ : ∃ w : Int, w = v % 256 := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w : Int, w = v / 256 % 256 := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w : Int, w = v / 65536 % 4 := ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ : ∃ w : Int, w = FEE % 65536 := ⟨_, rfl⟩
    obtain ⟨fh, hfh⟩ : ∃ w : Int, w = FEE / 65536 % 65536 := ⟨_, rfl⟩
    try rw [← hw0]
    try rw [← hw1]
    try rw [← hw2]
    try rw [← hfl]
    try rw [← hfh]
    have d1 : v / 256 / 256 = v / 65536 := by omega
    have ev : v = w0 + 256 * w1 + 65536 * w2 := by omega
    have eF : FEE = fl + 65536 * fh := by omega
    have p00 := pm P0 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p01 := pm P0 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p02 := pm P0 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have p10 := pm P1 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p11 := pm P1 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p12 := pm P1 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have hsum : (P0 * w0 - fl * 103 - FR) + 256 * (P0 * w1 - fl * 29) + 65536 * (P0 * w2 + P1 * w0 - fh * 103)
        + 16777216 * (P1 * w1 - fh * 29) + 4294967296 * (P1 * w2) = 0 := by
      have e1 : bf = P0 + 65536 * P1 := hbf
      rw [e1, ev, eF] at hE
      linear_combination hE
    try rw [bits8 v hv0, ← hw0]
    try rw [bits8' v hv0, ← hw1]
    try rw [bits2' v hv0, ← hw2]
    try rw [bits13 FR hFR0 (by omega)]
    try rw [bits13 (7526 - FR) (by omega) (by omega)]
    obtain ⟨cc1, hcc1⟩ : ∃ c : Int, c = (((P0 * w0 - fl * 103 - FR) * 1 + (P0 * w1 - fl * 29) * 256) / 65536 + 131072) := ⟨_, rfl⟩
    try rw [← hcc1]
    have hcc10 : 0 ≤ cc1 := by omega
    have hcc11 : cc1 < 262144 := by omega
    rw [bits18 cc1 hcc10 hcc11]
    obtain ⟨cc2, hcc2⟩ : ∃ c : Int, c = (((P0 * w0 - fl * 103 - FR) * 1 + (P0 * w1 - fl * 29) * 256 + (P0 * w2 + P1 * w0 - fh * 103) * 65536) / 16777216 + 131072) := ⟨_, rfl⟩
    try rw [← hcc2]
    have hcc20 : 0 ≤ cc2 := by omega
    have hcc21 : cc2 < 262144 := by omega
    rw [bits18 cc2 hcc20 hcc21]
    omega
  · intro r hr
    have hf' := hf r
    have hw' := hw r
    simp only [Specie.Extracted.FeeDeriv.ogc3, mc, hP, col4842, col4843, col4844, col4845, col4846, col4847, col4848, col4849, col4850, col4851, col4852, col4853, col4854, col4855, col4856, col4857, col4858, col4859, col4860, col4861, col4862, col4863, col4864, col4865, col4866, col4867, col4868, col4869, col4870, col4871, col4872, col4873, col4874, col4875, col4876, col4877, col4878, col4879, col4880, col4881, col4882, col4883, col4884, col4885, col4886, col4887, col4888, col4889, col4890, col4891, col4892, col4893, col4894, col4895, col4896, col4897, col4898, col4899, col4900, col4901, col4902, col4903, col4904, col4905, col4906, col4907, col4908, col4909, col4910, col4911, col4912, col4913, col4914, col4915, col4916, col4917, col4918, col4919, col4920, col4921, col4922, col4923, col4924, col4925, col4926, col4927, col4928, col4929, col4930, col4931, col4932, col4933, col4934, col4935, col4936, col4937, col4938, col4939, col4940, col4941, col4942, col4943, col4944, col4945, col4946, col4947, col4948, col4949, col4950, col4951, col4952, col4953, col4954, col4955, col4956, col4957, col2658, col2659, col4827, col4828, Specie.Machines.HbOf.col_unb2963, col_unb4378, col_unb4380, Specie.Machines.ColBuilder.c4842, Specie.Machines.ColBuilder.c4843, Specie.Machines.ColBuilder.c4844, Specie.Machines.ColBuilder.c4845, Specie.Machines.ColBuilder.c4846, Specie.Machines.ColBuilder.c4847, Specie.Machines.ColBuilder.c4848, Specie.Machines.ColBuilder.c4849, Specie.Machines.ColBuilder.c4850, Specie.Machines.ColBuilder.c4851, Specie.Machines.ColBuilder.c4852, Specie.Machines.ColBuilder.c4853, Specie.Machines.ColBuilder.c4854, Specie.Machines.ColBuilder.c4855, Specie.Machines.ColBuilder.c4856, Specie.Machines.ColBuilder.c4857, Specie.Machines.ColBuilder.c4858, Specie.Machines.ColBuilder.c4859, Specie.Machines.ColBuilder.c4860, Specie.Machines.ColBuilder.c4861, Specie.Machines.ColBuilder.c4862, Specie.Machines.ColBuilder.c4863, Specie.Machines.ColBuilder.c4864, Specie.Machines.ColBuilder.c4865, Specie.Machines.ColBuilder.c4866, Specie.Machines.ColBuilder.c4867, Specie.Machines.ColBuilder.c4868, Specie.Machines.ColBuilder.c4869, Specie.Machines.ColBuilder.c4870, Specie.Machines.ColBuilder.c4871, Specie.Machines.ColBuilder.c4872, Specie.Machines.ColBuilder.c4873, Specie.Machines.ColBuilder.c4874, Specie.Machines.ColBuilder.c4875, Specie.Machines.ColBuilder.c4876, Specie.Machines.ColBuilder.c4877, Specie.Machines.ColBuilder.c4878, Specie.Machines.ColBuilder.c4879, Specie.Machines.ColBuilder.c4880, Specie.Machines.ColBuilder.c4881, Specie.Machines.ColBuilder.c4882, Specie.Machines.ColBuilder.c4883, Specie.Machines.ColBuilder.c4884, Specie.Machines.ColBuilder.c4885, Specie.Machines.ColBuilder.c4886, Specie.Machines.ColBuilder.c4887, Specie.Machines.ColBuilder.c4888, Specie.Machines.ColBuilder.c4889, Specie.Machines.ColBuilder.c4890, Specie.Machines.ColBuilder.c4891, Specie.Machines.ColBuilder.c4892, Specie.Machines.ColBuilder.c4893, Specie.Machines.ColBuilder.c4894, Specie.Machines.ColBuilder.c4895, Specie.Machines.ColBuilder.c4896, Specie.Machines.ColBuilder.c4897, Specie.Machines.ColBuilder.c4898, Specie.Machines.ColBuilder.c4899, Specie.Machines.ColBuilder.c4900, Specie.Machines.ColBuilder.c4901, Specie.Machines.ColBuilder.c4902, Specie.Machines.ColBuilder.c4903, Specie.Machines.ColBuilder.c4904, Specie.Machines.ColBuilder.c4905, Specie.Machines.ColBuilder.c4906, Specie.Machines.ColBuilder.c4907, Specie.Machines.ColBuilder.c4908, Specie.Machines.ColBuilder.c4909, Specie.Machines.ColBuilder.c4910, Specie.Machines.ColBuilder.c4911, Specie.Machines.ColBuilder.c4912, Specie.Machines.ColBuilder.c4913, Specie.Machines.ColBuilder.c4914, Specie.Machines.ColBuilder.c4915, Specie.Machines.ColBuilder.c4916, Specie.Machines.ColBuilder.c4917, Specie.Machines.ColBuilder.c4918, Specie.Machines.ColBuilder.c4919, Specie.Machines.ColBuilder.c4920, Specie.Machines.ColBuilder.c4921, Specie.Machines.ColBuilder.c4922, Specie.Machines.ColBuilder.c4923, Specie.Machines.ColBuilder.c4924, Specie.Machines.ColBuilder.c4925, Specie.Machines.ColBuilder.c4926, Specie.Machines.ColBuilder.c4927, Specie.Machines.ColBuilder.c4928, Specie.Machines.ColBuilder.c4929, Specie.Machines.ColBuilder.c4930, Specie.Machines.ColBuilder.c4931, Specie.Machines.ColBuilder.c4932, Specie.Machines.ColBuilder.c4933, Specie.Machines.ColBuilder.c4934, Specie.Machines.ColBuilder.c4935, Specie.Machines.ColBuilder.c4936, Specie.Machines.ColBuilder.c4937, Specie.Machines.ColBuilder.c4938, Specie.Machines.ColBuilder.c4939, Specie.Machines.ColBuilder.c4940, Specie.Machines.ColBuilder.c4941, Specie.Machines.ColBuilder.c4942, Specie.Machines.ColBuilder.c4943, Specie.Machines.ColBuilder.c4944, Specie.Machines.ColBuilder.c4945, Specie.Machines.ColBuilder.c4946, Specie.Machines.ColBuilder.c4947, Specie.Machines.ColBuilder.c4948, Specie.Machines.ColBuilder.c4949, Specie.Machines.ColBuilder.c4950, Specie.Machines.ColBuilder.c4951, Specie.Machines.ColBuilder.c4952, Specie.Machines.ColBuilder.c4953, Specie.Machines.ColBuilder.c4954, Specie.Machines.ColBuilder.c4955, Specie.Machines.ColBuilder.c4956, Specie.Machines.ColBuilder.c4957, Specie.Machines.ColBuilder.c2658, Specie.Machines.ColBuilder.c2659]
    generalize fr r 2963 = f at *
    generalize fr r 4378 = s1 at *
    generalize fr r 4380 = s2 at *
    generalize Specie.Machines.ColBuilder.c4827 fr pp pub r = n at *
    generalize Specie.Machines.ColBuilder.c4828 fr pp pub r = m at *
    generalize pub 90 = P0 at *
    generalize pub 91 = P1 at *
    rcases hf' with rfl | rfl
    · simp
    obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hs1, hs2, hfee⟩ := hw' rfl
    simp only [one_mul]
    obtain ⟨v, hv⟩ : ∃ v : Int, v = 19 + 156 * s1 + 200 * s2 + 7300 * n + 104 * m := ⟨_, rfl⟩
    try rw [← hv]
    have hv0 : 0 ≤ v := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    have hv1 : v < 262144 := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    obtain ⟨bf, hbf⟩ : ∃ bf : Int, bf = P0 + 65536 * P1 := ⟨_, rfl⟩
    try rw [← hbf]
    obtain ⟨FEE, hFEE⟩ : ∃ F : Int, F = bf * v / 7527 := ⟨_, rfl⟩
    try rw [← hFEE]
    rw [← hv, ← hbf, ← hFEE] at hfee
    obtain ⟨FR, hFR⟩ : ∃ F : Int, F = bf * v % 7527 := ⟨_, rfl⟩
    try rw [← hFR]
    have hE : bf * v = FEE * 7527 + FR := by rw [hFEE, hFR]; omega
    have hb0 : 0 ≤ bf := by omega
    have hb1 : bf ≤ 4294967295 := by omega
    have hbv : bf * v ≤ 4294967295 * 262143 := by nlinarith
    have hbv0 : 0 ≤ bf * v := mul_nonneg hb0 hv0
    have hFEE1 : FEE < 4294967296 := hfee
    have hFEE0 : 0 ≤ FEE := by omega
    have hFR0 : 0 ≤ FR := by omega
    have hFR1 : FR < 7527 := by omega
    have eb0 : bf % 65536 = P0 := by omega
    have eb1 : bf / 65536 = P1 := by omega
    try rw [eb0]
    try rw [eb1]
    obtain ⟨w0, hw0⟩ : ∃ w : Int, w = v % 256 := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w : Int, w = v / 256 % 256 := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w : Int, w = v / 65536 % 4 := ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ : ∃ w : Int, w = FEE % 65536 := ⟨_, rfl⟩
    obtain ⟨fh, hfh⟩ : ∃ w : Int, w = FEE / 65536 % 65536 := ⟨_, rfl⟩
    try rw [← hw0]
    try rw [← hw1]
    try rw [← hw2]
    try rw [← hfl]
    try rw [← hfh]
    have d1 : v / 256 / 256 = v / 65536 := by omega
    have ev : v = w0 + 256 * w1 + 65536 * w2 := by omega
    have eF : FEE = fl + 65536 * fh := by omega
    have p00 := pm P0 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p01 := pm P0 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p02 := pm P0 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have p10 := pm P1 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p11 := pm P1 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p12 := pm P1 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have hsum : (P0 * w0 - fl * 103 - FR) + 256 * (P0 * w1 - fl * 29) + 65536 * (P0 * w2 + P1 * w0 - fh * 103)
        + 16777216 * (P1 * w1 - fh * 29) + 4294967296 * (P1 * w2) = 0 := by
      have e1 : bf = P0 + 65536 * P1 := hbf
      rw [e1, ev, eF] at hE
      linear_combination hE
    try rw [bits8 v hv0, ← hw0]
    try rw [bits8' v hv0, ← hw1]
    try rw [bits2' v hv0, ← hw2]
    try rw [bits13 FR hFR0 (by omega)]
    try rw [bits13 (7526 - FR) (by omega) (by omega)]
    obtain ⟨cc0, hcc0⟩ : ∃ c : Int, c = (((P0 * w0 - fl * 103 - FR) * 1) / 256 + 131072) := ⟨_, rfl⟩
    try rw [← hcc0]
    have hcc00 : 0 ≤ cc0 := by omega
    have hcc01 : cc0 < 262144 := by omega
    rw [bits18 cc0 hcc00 hcc01]
    omega
  · intro r hr
    have hf' := hf r
    have hw' := hw r
    simp only [Specie.Extracted.FeeDeriv.ogc4, mc, hP, col4842, col4843, col4844, col4845, col4846, col4847, col4848, col4849, col4850, col4851, col4852, col4853, col4854, col4855, col4856, col4857, col4858, col4859, col4860, col4861, col4862, col4863, col4864, col4865, col4866, col4867, col4868, col4869, col4870, col4871, col4872, col4873, col4874, col4875, col4876, col4877, col4878, col4879, col4880, col4881, col4882, col4883, col4884, col4885, col4886, col4887, col4888, col4889, col4890, col4891, col4892, col4893, col4894, col4895, col4896, col4897, col4898, col4899, col4900, col4901, col4902, col4903, col4904, col4905, col4906, col4907, col4908, col4909, col4910, col4911, col4912, col4913, col4914, col4915, col4916, col4917, col4918, col4919, col4920, col4921, col4922, col4923, col4924, col4925, col4926, col4927, col4928, col4929, col4930, col4931, col4932, col4933, col4934, col4935, col4936, col4937, col4938, col4939, col4940, col4941, col4942, col4943, col4944, col4945, col4946, col4947, col4948, col4949, col4950, col4951, col4952, col4953, col4954, col4955, col4956, col4957, col2658, col2659, col4827, col4828, Specie.Machines.HbOf.col_unb2963, col_unb4378, col_unb4380, Specie.Machines.ColBuilder.c4842, Specie.Machines.ColBuilder.c4843, Specie.Machines.ColBuilder.c4844, Specie.Machines.ColBuilder.c4845, Specie.Machines.ColBuilder.c4846, Specie.Machines.ColBuilder.c4847, Specie.Machines.ColBuilder.c4848, Specie.Machines.ColBuilder.c4849, Specie.Machines.ColBuilder.c4850, Specie.Machines.ColBuilder.c4851, Specie.Machines.ColBuilder.c4852, Specie.Machines.ColBuilder.c4853, Specie.Machines.ColBuilder.c4854, Specie.Machines.ColBuilder.c4855, Specie.Machines.ColBuilder.c4856, Specie.Machines.ColBuilder.c4857, Specie.Machines.ColBuilder.c4858, Specie.Machines.ColBuilder.c4859, Specie.Machines.ColBuilder.c4860, Specie.Machines.ColBuilder.c4861, Specie.Machines.ColBuilder.c4862, Specie.Machines.ColBuilder.c4863, Specie.Machines.ColBuilder.c4864, Specie.Machines.ColBuilder.c4865, Specie.Machines.ColBuilder.c4866, Specie.Machines.ColBuilder.c4867, Specie.Machines.ColBuilder.c4868, Specie.Machines.ColBuilder.c4869, Specie.Machines.ColBuilder.c4870, Specie.Machines.ColBuilder.c4871, Specie.Machines.ColBuilder.c4872, Specie.Machines.ColBuilder.c4873, Specie.Machines.ColBuilder.c4874, Specie.Machines.ColBuilder.c4875, Specie.Machines.ColBuilder.c4876, Specie.Machines.ColBuilder.c4877, Specie.Machines.ColBuilder.c4878, Specie.Machines.ColBuilder.c4879, Specie.Machines.ColBuilder.c4880, Specie.Machines.ColBuilder.c4881, Specie.Machines.ColBuilder.c4882, Specie.Machines.ColBuilder.c4883, Specie.Machines.ColBuilder.c4884, Specie.Machines.ColBuilder.c4885, Specie.Machines.ColBuilder.c4886, Specie.Machines.ColBuilder.c4887, Specie.Machines.ColBuilder.c4888, Specie.Machines.ColBuilder.c4889, Specie.Machines.ColBuilder.c4890, Specie.Machines.ColBuilder.c4891, Specie.Machines.ColBuilder.c4892, Specie.Machines.ColBuilder.c4893, Specie.Machines.ColBuilder.c4894, Specie.Machines.ColBuilder.c4895, Specie.Machines.ColBuilder.c4896, Specie.Machines.ColBuilder.c4897, Specie.Machines.ColBuilder.c4898, Specie.Machines.ColBuilder.c4899, Specie.Machines.ColBuilder.c4900, Specie.Machines.ColBuilder.c4901, Specie.Machines.ColBuilder.c4902, Specie.Machines.ColBuilder.c4903, Specie.Machines.ColBuilder.c4904, Specie.Machines.ColBuilder.c4905, Specie.Machines.ColBuilder.c4906, Specie.Machines.ColBuilder.c4907, Specie.Machines.ColBuilder.c4908, Specie.Machines.ColBuilder.c4909, Specie.Machines.ColBuilder.c4910, Specie.Machines.ColBuilder.c4911, Specie.Machines.ColBuilder.c4912, Specie.Machines.ColBuilder.c4913, Specie.Machines.ColBuilder.c4914, Specie.Machines.ColBuilder.c4915, Specie.Machines.ColBuilder.c4916, Specie.Machines.ColBuilder.c4917, Specie.Machines.ColBuilder.c4918, Specie.Machines.ColBuilder.c4919, Specie.Machines.ColBuilder.c4920, Specie.Machines.ColBuilder.c4921, Specie.Machines.ColBuilder.c4922, Specie.Machines.ColBuilder.c4923, Specie.Machines.ColBuilder.c4924, Specie.Machines.ColBuilder.c4925, Specie.Machines.ColBuilder.c4926, Specie.Machines.ColBuilder.c4927, Specie.Machines.ColBuilder.c4928, Specie.Machines.ColBuilder.c4929, Specie.Machines.ColBuilder.c4930, Specie.Machines.ColBuilder.c4931, Specie.Machines.ColBuilder.c4932, Specie.Machines.ColBuilder.c4933, Specie.Machines.ColBuilder.c4934, Specie.Machines.ColBuilder.c4935, Specie.Machines.ColBuilder.c4936, Specie.Machines.ColBuilder.c4937, Specie.Machines.ColBuilder.c4938, Specie.Machines.ColBuilder.c4939, Specie.Machines.ColBuilder.c4940, Specie.Machines.ColBuilder.c4941, Specie.Machines.ColBuilder.c4942, Specie.Machines.ColBuilder.c4943, Specie.Machines.ColBuilder.c4944, Specie.Machines.ColBuilder.c4945, Specie.Machines.ColBuilder.c4946, Specie.Machines.ColBuilder.c4947, Specie.Machines.ColBuilder.c4948, Specie.Machines.ColBuilder.c4949, Specie.Machines.ColBuilder.c4950, Specie.Machines.ColBuilder.c4951, Specie.Machines.ColBuilder.c4952, Specie.Machines.ColBuilder.c4953, Specie.Machines.ColBuilder.c4954, Specie.Machines.ColBuilder.c4955, Specie.Machines.ColBuilder.c4956, Specie.Machines.ColBuilder.c4957, Specie.Machines.ColBuilder.c2658, Specie.Machines.ColBuilder.c2659]
    generalize fr r 2963 = f at *
    generalize fr r 4378 = s1 at *
    generalize fr r 4380 = s2 at *
    generalize Specie.Machines.ColBuilder.c4827 fr pp pub r = n at *
    generalize Specie.Machines.ColBuilder.c4828 fr pp pub r = m at *
    generalize pub 90 = P0 at *
    generalize pub 91 = P1 at *
    rcases hf' with rfl | rfl
    · simp
    obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hs1, hs2, hfee⟩ := hw' rfl
    simp only [one_mul]
    obtain ⟨v, hv⟩ : ∃ v : Int, v = 19 + 156 * s1 + 200 * s2 + 7300 * n + 104 * m := ⟨_, rfl⟩
    try rw [← hv]
    have hv0 : 0 ≤ v := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    have hv1 : v < 262144 := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    obtain ⟨bf, hbf⟩ : ∃ bf : Int, bf = P0 + 65536 * P1 := ⟨_, rfl⟩
    try rw [← hbf]
    obtain ⟨FEE, hFEE⟩ : ∃ F : Int, F = bf * v / 7527 := ⟨_, rfl⟩
    try rw [← hFEE]
    rw [← hv, ← hbf, ← hFEE] at hfee
    obtain ⟨FR, hFR⟩ : ∃ F : Int, F = bf * v % 7527 := ⟨_, rfl⟩
    try rw [← hFR]
    have hE : bf * v = FEE * 7527 + FR := by rw [hFEE, hFR]; omega
    have hb0 : 0 ≤ bf := by omega
    have hb1 : bf ≤ 4294967295 := by omega
    have hbv : bf * v ≤ 4294967295 * 262143 := by nlinarith
    have hbv0 : 0 ≤ bf * v := mul_nonneg hb0 hv0
    have hFEE1 : FEE < 4294967296 := hfee
    have hFEE0 : 0 ≤ FEE := by omega
    have hFR0 : 0 ≤ FR := by omega
    have hFR1 : FR < 7527 := by omega
    have eb0 : bf % 65536 = P0 := by omega
    have eb1 : bf / 65536 = P1 := by omega
    try rw [eb0]
    try rw [eb1]
    obtain ⟨w0, hw0⟩ : ∃ w : Int, w = v % 256 := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w : Int, w = v / 256 % 256 := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w : Int, w = v / 65536 % 4 := ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ : ∃ w : Int, w = FEE % 65536 := ⟨_, rfl⟩
    obtain ⟨fh, hfh⟩ : ∃ w : Int, w = FEE / 65536 % 65536 := ⟨_, rfl⟩
    try rw [← hw0]
    try rw [← hw1]
    try rw [← hw2]
    try rw [← hfl]
    try rw [← hfh]
    have d1 : v / 256 / 256 = v / 65536 := by omega
    have ev : v = w0 + 256 * w1 + 65536 * w2 := by omega
    have eF : FEE = fl + 65536 * fh := by omega
    have p00 := pm P0 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p01 := pm P0 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p02 := pm P0 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have p10 := pm P1 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p11 := pm P1 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p12 := pm P1 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have hsum : (P0 * w0 - fl * 103 - FR) + 256 * (P0 * w1 - fl * 29) + 65536 * (P0 * w2 + P1 * w0 - fh * 103)
        + 16777216 * (P1 * w1 - fh * 29) + 4294967296 * (P1 * w2) = 0 := by
      have e1 : bf = P0 + 65536 * P1 := hbf
      rw [e1, ev, eF] at hE
      linear_combination hE
    try rw [bits8 v hv0, ← hw0]
    try rw [bits8' v hv0, ← hw1]
    try rw [bits2' v hv0, ← hw2]
    try rw [bits13 FR hFR0 (by omega)]
    try rw [bits13 (7526 - FR) (by omega) (by omega)]
    obtain ⟨cc0, hcc0⟩ : ∃ c : Int, c = (((P0 * w0 - fl * 103 - FR) * 1) / 256 + 131072) := ⟨_, rfl⟩
    try rw [← hcc0]
    have hcc00 : 0 ≤ cc0 := by omega
    have hcc01 : cc0 < 262144 := by omega
    rw [bits18 cc0 hcc00 hcc01]
    obtain ⟨cc1, hcc1⟩ : ∃ c : Int, c = (((P0 * w0 - fl * 103 - FR) * 1 + (P0 * w1 - fl * 29) * 256) / 65536 + 131072) := ⟨_, rfl⟩
    try rw [← hcc1]
    have hcc10 : 0 ≤ cc1 := by omega
    have hcc11 : cc1 < 262144 := by omega
    rw [bits18 cc1 hcc10 hcc11]
    omega
  · intro r hr
    have hf' := hf r
    have hw' := hw r
    simp only [Specie.Extracted.FeeDeriv.ogc5, mc, hP, col4842, col4843, col4844, col4845, col4846, col4847, col4848, col4849, col4850, col4851, col4852, col4853, col4854, col4855, col4856, col4857, col4858, col4859, col4860, col4861, col4862, col4863, col4864, col4865, col4866, col4867, col4868, col4869, col4870, col4871, col4872, col4873, col4874, col4875, col4876, col4877, col4878, col4879, col4880, col4881, col4882, col4883, col4884, col4885, col4886, col4887, col4888, col4889, col4890, col4891, col4892, col4893, col4894, col4895, col4896, col4897, col4898, col4899, col4900, col4901, col4902, col4903, col4904, col4905, col4906, col4907, col4908, col4909, col4910, col4911, col4912, col4913, col4914, col4915, col4916, col4917, col4918, col4919, col4920, col4921, col4922, col4923, col4924, col4925, col4926, col4927, col4928, col4929, col4930, col4931, col4932, col4933, col4934, col4935, col4936, col4937, col4938, col4939, col4940, col4941, col4942, col4943, col4944, col4945, col4946, col4947, col4948, col4949, col4950, col4951, col4952, col4953, col4954, col4955, col4956, col4957, col2658, col2659, col4827, col4828, Specie.Machines.HbOf.col_unb2963, col_unb4378, col_unb4380, Specie.Machines.ColBuilder.c4842, Specie.Machines.ColBuilder.c4843, Specie.Machines.ColBuilder.c4844, Specie.Machines.ColBuilder.c4845, Specie.Machines.ColBuilder.c4846, Specie.Machines.ColBuilder.c4847, Specie.Machines.ColBuilder.c4848, Specie.Machines.ColBuilder.c4849, Specie.Machines.ColBuilder.c4850, Specie.Machines.ColBuilder.c4851, Specie.Machines.ColBuilder.c4852, Specie.Machines.ColBuilder.c4853, Specie.Machines.ColBuilder.c4854, Specie.Machines.ColBuilder.c4855, Specie.Machines.ColBuilder.c4856, Specie.Machines.ColBuilder.c4857, Specie.Machines.ColBuilder.c4858, Specie.Machines.ColBuilder.c4859, Specie.Machines.ColBuilder.c4860, Specie.Machines.ColBuilder.c4861, Specie.Machines.ColBuilder.c4862, Specie.Machines.ColBuilder.c4863, Specie.Machines.ColBuilder.c4864, Specie.Machines.ColBuilder.c4865, Specie.Machines.ColBuilder.c4866, Specie.Machines.ColBuilder.c4867, Specie.Machines.ColBuilder.c4868, Specie.Machines.ColBuilder.c4869, Specie.Machines.ColBuilder.c4870, Specie.Machines.ColBuilder.c4871, Specie.Machines.ColBuilder.c4872, Specie.Machines.ColBuilder.c4873, Specie.Machines.ColBuilder.c4874, Specie.Machines.ColBuilder.c4875, Specie.Machines.ColBuilder.c4876, Specie.Machines.ColBuilder.c4877, Specie.Machines.ColBuilder.c4878, Specie.Machines.ColBuilder.c4879, Specie.Machines.ColBuilder.c4880, Specie.Machines.ColBuilder.c4881, Specie.Machines.ColBuilder.c4882, Specie.Machines.ColBuilder.c4883, Specie.Machines.ColBuilder.c4884, Specie.Machines.ColBuilder.c4885, Specie.Machines.ColBuilder.c4886, Specie.Machines.ColBuilder.c4887, Specie.Machines.ColBuilder.c4888, Specie.Machines.ColBuilder.c4889, Specie.Machines.ColBuilder.c4890, Specie.Machines.ColBuilder.c4891, Specie.Machines.ColBuilder.c4892, Specie.Machines.ColBuilder.c4893, Specie.Machines.ColBuilder.c4894, Specie.Machines.ColBuilder.c4895, Specie.Machines.ColBuilder.c4896, Specie.Machines.ColBuilder.c4897, Specie.Machines.ColBuilder.c4898, Specie.Machines.ColBuilder.c4899, Specie.Machines.ColBuilder.c4900, Specie.Machines.ColBuilder.c4901, Specie.Machines.ColBuilder.c4902, Specie.Machines.ColBuilder.c4903, Specie.Machines.ColBuilder.c4904, Specie.Machines.ColBuilder.c4905, Specie.Machines.ColBuilder.c4906, Specie.Machines.ColBuilder.c4907, Specie.Machines.ColBuilder.c4908, Specie.Machines.ColBuilder.c4909, Specie.Machines.ColBuilder.c4910, Specie.Machines.ColBuilder.c4911, Specie.Machines.ColBuilder.c4912, Specie.Machines.ColBuilder.c4913, Specie.Machines.ColBuilder.c4914, Specie.Machines.ColBuilder.c4915, Specie.Machines.ColBuilder.c4916, Specie.Machines.ColBuilder.c4917, Specie.Machines.ColBuilder.c4918, Specie.Machines.ColBuilder.c4919, Specie.Machines.ColBuilder.c4920, Specie.Machines.ColBuilder.c4921, Specie.Machines.ColBuilder.c4922, Specie.Machines.ColBuilder.c4923, Specie.Machines.ColBuilder.c4924, Specie.Machines.ColBuilder.c4925, Specie.Machines.ColBuilder.c4926, Specie.Machines.ColBuilder.c4927, Specie.Machines.ColBuilder.c4928, Specie.Machines.ColBuilder.c4929, Specie.Machines.ColBuilder.c4930, Specie.Machines.ColBuilder.c4931, Specie.Machines.ColBuilder.c4932, Specie.Machines.ColBuilder.c4933, Specie.Machines.ColBuilder.c4934, Specie.Machines.ColBuilder.c4935, Specie.Machines.ColBuilder.c4936, Specie.Machines.ColBuilder.c4937, Specie.Machines.ColBuilder.c4938, Specie.Machines.ColBuilder.c4939, Specie.Machines.ColBuilder.c4940, Specie.Machines.ColBuilder.c4941, Specie.Machines.ColBuilder.c4942, Specie.Machines.ColBuilder.c4943, Specie.Machines.ColBuilder.c4944, Specie.Machines.ColBuilder.c4945, Specie.Machines.ColBuilder.c4946, Specie.Machines.ColBuilder.c4947, Specie.Machines.ColBuilder.c4948, Specie.Machines.ColBuilder.c4949, Specie.Machines.ColBuilder.c4950, Specie.Machines.ColBuilder.c4951, Specie.Machines.ColBuilder.c4952, Specie.Machines.ColBuilder.c4953, Specie.Machines.ColBuilder.c4954, Specie.Machines.ColBuilder.c4955, Specie.Machines.ColBuilder.c4956, Specie.Machines.ColBuilder.c4957, Specie.Machines.ColBuilder.c2658, Specie.Machines.ColBuilder.c2659]
    generalize fr r 2963 = f at *
    generalize fr r 4378 = s1 at *
    generalize fr r 4380 = s2 at *
    generalize Specie.Machines.ColBuilder.c4827 fr pp pub r = n at *
    generalize Specie.Machines.ColBuilder.c4828 fr pp pub r = m at *
    generalize pub 90 = P0 at *
    generalize pub 91 = P1 at *
    rcases hf' with rfl | rfl
    · simp
    obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hs1, hs2, hfee⟩ := hw' rfl
    simp only [one_mul]
    obtain ⟨v, hv⟩ : ∃ v : Int, v = 19 + 156 * s1 + 200 * s2 + 7300 * n + 104 * m := ⟨_, rfl⟩
    try rw [← hv]
    have hv0 : 0 ≤ v := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    have hv1 : v < 262144 := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    obtain ⟨bf, hbf⟩ : ∃ bf : Int, bf = P0 + 65536 * P1 := ⟨_, rfl⟩
    try rw [← hbf]
    obtain ⟨FEE, hFEE⟩ : ∃ F : Int, F = bf * v / 7527 := ⟨_, rfl⟩
    try rw [← hFEE]
    rw [← hv, ← hbf, ← hFEE] at hfee
    obtain ⟨FR, hFR⟩ : ∃ F : Int, F = bf * v % 7527 := ⟨_, rfl⟩
    try rw [← hFR]
    have hE : bf * v = FEE * 7527 + FR := by rw [hFEE, hFR]; omega
    have hb0 : 0 ≤ bf := by omega
    have hb1 : bf ≤ 4294967295 := by omega
    have hbv : bf * v ≤ 4294967295 * 262143 := by nlinarith
    have hbv0 : 0 ≤ bf * v := mul_nonneg hb0 hv0
    have hFEE1 : FEE < 4294967296 := hfee
    have hFEE0 : 0 ≤ FEE := by omega
    have hFR0 : 0 ≤ FR := by omega
    have hFR1 : FR < 7527 := by omega
    have eb0 : bf % 65536 = P0 := by omega
    have eb1 : bf / 65536 = P1 := by omega
    try rw [eb0]
    try rw [eb1]
    obtain ⟨w0, hw0⟩ : ∃ w : Int, w = v % 256 := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w : Int, w = v / 256 % 256 := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w : Int, w = v / 65536 % 4 := ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ : ∃ w : Int, w = FEE % 65536 := ⟨_, rfl⟩
    obtain ⟨fh, hfh⟩ : ∃ w : Int, w = FEE / 65536 % 65536 := ⟨_, rfl⟩
    try rw [← hw0]
    try rw [← hw1]
    try rw [← hw2]
    try rw [← hfl]
    try rw [← hfh]
    have d1 : v / 256 / 256 = v / 65536 := by omega
    have ev : v = w0 + 256 * w1 + 65536 * w2 := by omega
    have eF : FEE = fl + 65536 * fh := by omega
    have p00 := pm P0 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p01 := pm P0 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p02 := pm P0 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have p10 := pm P1 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p11 := pm P1 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p12 := pm P1 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have hsum : (P0 * w0 - fl * 103 - FR) + 256 * (P0 * w1 - fl * 29) + 65536 * (P0 * w2 + P1 * w0 - fh * 103)
        + 16777216 * (P1 * w1 - fh * 29) + 4294967296 * (P1 * w2) = 0 := by
      have e1 : bf = P0 + 65536 * P1 := hbf
      rw [e1, ev, eF] at hE
      linear_combination hE
    try rw [bits8 v hv0, ← hw0]
    try rw [bits8' v hv0, ← hw1]
    try rw [bits2' v hv0, ← hw2]
    try rw [bits13 FR hFR0 (by omega)]
    try rw [bits13 (7526 - FR) (by omega) (by omega)]
    obtain ⟨cc2, hcc2⟩ : ∃ c : Int, c = (((P0 * w0 - fl * 103 - FR) * 1 + (P0 * w1 - fl * 29) * 256 + (P0 * w2 + P1 * w0 - fh * 103) * 65536) / 16777216 + 131072) := ⟨_, rfl⟩
    try rw [← hcc2]
    have hcc20 : 0 ≤ cc2 := by omega
    have hcc21 : cc2 < 262144 := by omega
    rw [bits18 cc2 hcc20 hcc21]
    obtain ⟨cc3, hcc3⟩ : ∃ c : Int, c = (((P0 * w0 - fl * 103 - FR) * 1 + (P0 * w1 - fl * 29) * 256 + (P0 * w2 + P1 * w0 - fh * 103) * 65536 + (P1 * w1 - fh * 29) * 16777216) / 4294967296 + 131072) := ⟨_, rfl⟩
    try rw [← hcc3]
    have hcc30 : 0 ≤ cc3 := by omega
    have hcc31 : cc3 < 262144 := by omega
    rw [bits18 cc3 hcc30 hcc31]
    omega
  · intro r hr
    have hf' := hf r
    have hw' := hw r
    simp only [Specie.Extracted.FeeDeriv.ogc6, mc, hP, col4842, col4843, col4844, col4845, col4846, col4847, col4848, col4849, col4850, col4851, col4852, col4853, col4854, col4855, col4856, col4857, col4858, col4859, col4860, col4861, col4862, col4863, col4864, col4865, col4866, col4867, col4868, col4869, col4870, col4871, col4872, col4873, col4874, col4875, col4876, col4877, col4878, col4879, col4880, col4881, col4882, col4883, col4884, col4885, col4886, col4887, col4888, col4889, col4890, col4891, col4892, col4893, col4894, col4895, col4896, col4897, col4898, col4899, col4900, col4901, col4902, col4903, col4904, col4905, col4906, col4907, col4908, col4909, col4910, col4911, col4912, col4913, col4914, col4915, col4916, col4917, col4918, col4919, col4920, col4921, col4922, col4923, col4924, col4925, col4926, col4927, col4928, col4929, col4930, col4931, col4932, col4933, col4934, col4935, col4936, col4937, col4938, col4939, col4940, col4941, col4942, col4943, col4944, col4945, col4946, col4947, col4948, col4949, col4950, col4951, col4952, col4953, col4954, col4955, col4956, col4957, col2658, col2659, col4827, col4828, Specie.Machines.HbOf.col_unb2963, col_unb4378, col_unb4380, Specie.Machines.ColBuilder.c4842, Specie.Machines.ColBuilder.c4843, Specie.Machines.ColBuilder.c4844, Specie.Machines.ColBuilder.c4845, Specie.Machines.ColBuilder.c4846, Specie.Machines.ColBuilder.c4847, Specie.Machines.ColBuilder.c4848, Specie.Machines.ColBuilder.c4849, Specie.Machines.ColBuilder.c4850, Specie.Machines.ColBuilder.c4851, Specie.Machines.ColBuilder.c4852, Specie.Machines.ColBuilder.c4853, Specie.Machines.ColBuilder.c4854, Specie.Machines.ColBuilder.c4855, Specie.Machines.ColBuilder.c4856, Specie.Machines.ColBuilder.c4857, Specie.Machines.ColBuilder.c4858, Specie.Machines.ColBuilder.c4859, Specie.Machines.ColBuilder.c4860, Specie.Machines.ColBuilder.c4861, Specie.Machines.ColBuilder.c4862, Specie.Machines.ColBuilder.c4863, Specie.Machines.ColBuilder.c4864, Specie.Machines.ColBuilder.c4865, Specie.Machines.ColBuilder.c4866, Specie.Machines.ColBuilder.c4867, Specie.Machines.ColBuilder.c4868, Specie.Machines.ColBuilder.c4869, Specie.Machines.ColBuilder.c4870, Specie.Machines.ColBuilder.c4871, Specie.Machines.ColBuilder.c4872, Specie.Machines.ColBuilder.c4873, Specie.Machines.ColBuilder.c4874, Specie.Machines.ColBuilder.c4875, Specie.Machines.ColBuilder.c4876, Specie.Machines.ColBuilder.c4877, Specie.Machines.ColBuilder.c4878, Specie.Machines.ColBuilder.c4879, Specie.Machines.ColBuilder.c4880, Specie.Machines.ColBuilder.c4881, Specie.Machines.ColBuilder.c4882, Specie.Machines.ColBuilder.c4883, Specie.Machines.ColBuilder.c4884, Specie.Machines.ColBuilder.c4885, Specie.Machines.ColBuilder.c4886, Specie.Machines.ColBuilder.c4887, Specie.Machines.ColBuilder.c4888, Specie.Machines.ColBuilder.c4889, Specie.Machines.ColBuilder.c4890, Specie.Machines.ColBuilder.c4891, Specie.Machines.ColBuilder.c4892, Specie.Machines.ColBuilder.c4893, Specie.Machines.ColBuilder.c4894, Specie.Machines.ColBuilder.c4895, Specie.Machines.ColBuilder.c4896, Specie.Machines.ColBuilder.c4897, Specie.Machines.ColBuilder.c4898, Specie.Machines.ColBuilder.c4899, Specie.Machines.ColBuilder.c4900, Specie.Machines.ColBuilder.c4901, Specie.Machines.ColBuilder.c4902, Specie.Machines.ColBuilder.c4903, Specie.Machines.ColBuilder.c4904, Specie.Machines.ColBuilder.c4905, Specie.Machines.ColBuilder.c4906, Specie.Machines.ColBuilder.c4907, Specie.Machines.ColBuilder.c4908, Specie.Machines.ColBuilder.c4909, Specie.Machines.ColBuilder.c4910, Specie.Machines.ColBuilder.c4911, Specie.Machines.ColBuilder.c4912, Specie.Machines.ColBuilder.c4913, Specie.Machines.ColBuilder.c4914, Specie.Machines.ColBuilder.c4915, Specie.Machines.ColBuilder.c4916, Specie.Machines.ColBuilder.c4917, Specie.Machines.ColBuilder.c4918, Specie.Machines.ColBuilder.c4919, Specie.Machines.ColBuilder.c4920, Specie.Machines.ColBuilder.c4921, Specie.Machines.ColBuilder.c4922, Specie.Machines.ColBuilder.c4923, Specie.Machines.ColBuilder.c4924, Specie.Machines.ColBuilder.c4925, Specie.Machines.ColBuilder.c4926, Specie.Machines.ColBuilder.c4927, Specie.Machines.ColBuilder.c4928, Specie.Machines.ColBuilder.c4929, Specie.Machines.ColBuilder.c4930, Specie.Machines.ColBuilder.c4931, Specie.Machines.ColBuilder.c4932, Specie.Machines.ColBuilder.c4933, Specie.Machines.ColBuilder.c4934, Specie.Machines.ColBuilder.c4935, Specie.Machines.ColBuilder.c4936, Specie.Machines.ColBuilder.c4937, Specie.Machines.ColBuilder.c4938, Specie.Machines.ColBuilder.c4939, Specie.Machines.ColBuilder.c4940, Specie.Machines.ColBuilder.c4941, Specie.Machines.ColBuilder.c4942, Specie.Machines.ColBuilder.c4943, Specie.Machines.ColBuilder.c4944, Specie.Machines.ColBuilder.c4945, Specie.Machines.ColBuilder.c4946, Specie.Machines.ColBuilder.c4947, Specie.Machines.ColBuilder.c4948, Specie.Machines.ColBuilder.c4949, Specie.Machines.ColBuilder.c4950, Specie.Machines.ColBuilder.c4951, Specie.Machines.ColBuilder.c4952, Specie.Machines.ColBuilder.c4953, Specie.Machines.ColBuilder.c4954, Specie.Machines.ColBuilder.c4955, Specie.Machines.ColBuilder.c4956, Specie.Machines.ColBuilder.c4957, Specie.Machines.ColBuilder.c2658, Specie.Machines.ColBuilder.c2659]
    generalize fr r 2963 = f at *
    generalize fr r 4378 = s1 at *
    generalize fr r 4380 = s2 at *
    generalize Specie.Machines.ColBuilder.c4827 fr pp pub r = n at *
    generalize Specie.Machines.ColBuilder.c4828 fr pp pub r = m at *
    generalize pub 90 = P0 at *
    generalize pub 91 = P1 at *
    rcases hf' with rfl | rfl
    · simp
    obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hs1, hs2, hfee⟩ := hw' rfl
    simp only [one_mul]
    obtain ⟨v, hv⟩ : ∃ v : Int, v = 19 + 156 * s1 + 200 * s2 + 7300 * n + 104 * m := ⟨_, rfl⟩
    try rw [← hv]
    have hv0 : 0 ≤ v := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    have hv1 : v < 262144 := by rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
    obtain ⟨bf, hbf⟩ : ∃ bf : Int, bf = P0 + 65536 * P1 := ⟨_, rfl⟩
    try rw [← hbf]
    obtain ⟨FEE, hFEE⟩ : ∃ F : Int, F = bf * v / 7527 := ⟨_, rfl⟩
    try rw [← hFEE]
    rw [← hv, ← hbf, ← hFEE] at hfee
    obtain ⟨FR, hFR⟩ : ∃ F : Int, F = bf * v % 7527 := ⟨_, rfl⟩
    try rw [← hFR]
    have hE : bf * v = FEE * 7527 + FR := by rw [hFEE, hFR]; omega
    have hb0 : 0 ≤ bf := by omega
    have hb1 : bf ≤ 4294967295 := by omega
    have hbv : bf * v ≤ 4294967295 * 262143 := by nlinarith
    have hbv0 : 0 ≤ bf * v := mul_nonneg hb0 hv0
    have hFEE1 : FEE < 4294967296 := hfee
    have hFEE0 : 0 ≤ FEE := by omega
    have hFR0 : 0 ≤ FR := by omega
    have hFR1 : FR < 7527 := by omega
    have eb0 : bf % 65536 = P0 := by omega
    have eb1 : bf / 65536 = P1 := by omega
    try rw [eb0]
    try rw [eb1]
    obtain ⟨w0, hw0⟩ : ∃ w : Int, w = v % 256 := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w : Int, w = v / 256 % 256 := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w : Int, w = v / 65536 % 4 := ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ : ∃ w : Int, w = FEE % 65536 := ⟨_, rfl⟩
    obtain ⟨fh, hfh⟩ : ∃ w : Int, w = FEE / 65536 % 65536 := ⟨_, rfl⟩
    try rw [← hw0]
    try rw [← hw1]
    try rw [← hw2]
    try rw [← hfl]
    try rw [← hfh]
    have d1 : v / 256 / 256 = v / 65536 := by omega
    have ev : v = w0 + 256 * w1 + 65536 * w2 := by omega
    have eF : FEE = fl + 65536 * fh := by omega
    have p00 := pm P0 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p01 := pm P0 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p02 := pm P0 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have p10 := pm P1 w0 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p11 := pm P1 w1 65535 255 (by omega) (by omega) (by omega) (by omega)
    have p12 := pm P1 w2 65535 3 (by omega) (by omega) (by omega) (by omega)
    have hsum : (P0 * w0 - fl * 103 - FR) + 256 * (P0 * w1 - fl * 29) + 65536 * (P0 * w2 + P1 * w0 - fh * 103)
        + 16777216 * (P1 * w1 - fh * 29) + 4294967296 * (P1 * w2) = 0 := by
      have e1 : bf = P0 + 65536 * P1 := hbf
      rw [e1, ev, eF] at hE
      linear_combination hE
    try rw [bits8 v hv0, ← hw0]
    try rw [bits8' v hv0, ← hw1]
    try rw [bits2' v hv0, ← hw2]
    try rw [bits13 FR hFR0 (by omega)]
    try rw [bits13 (7526 - FR) (by omega) (by omega)]
    obtain ⟨cc3, hcc3⟩ : ∃ c : Int, c = (((P0 * w0 - fl * 103 - FR) * 1 + (P0 * w1 - fl * 29) * 256 + (P0 * w2 + P1 * w0 - fh * 103) * 65536 + (P1 * w1 - fh * 29) * 16777216) / 4294967296 + 131072) := ⟨_, rfl⟩
    try rw [← hcc3]
    have hcc30 : 0 ≤ cc3 := by omega
    have hcc31 : cc3 < 262144 := by omega
    rw [bits18 cc3 hcc30 hcc31]
    omega

end Specie.Block.FeeSat
