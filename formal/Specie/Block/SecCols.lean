import Specie.Machines.ConstructProbe
import Specie.Machines.HbOf

/-!
Column lemmas for the security-fee division: col c equals the builder column c<c> by rfl,
for each builder column the division reads, plus the bit-sum lemmas.
It has no ledger dependency: the security-fee algebra (SecShard*, SecAlg) imports this file
instead of the gate ledger, so a ledger regeneration does not recompile it.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.SecCols

open Specie.Machines.ColBuilder (col)

theorem col538 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 538 fr pp pub r = Specie.Machines.ColBuilder.c538 fr pp pub r := rfl
theorem col539 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 539 fr pp pub r = Specie.Machines.ColBuilder.c539 fr pp pub r := rfl

theorem col5864 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5864 fr pp pub r = Specie.Machines.ColBuilder.c5864 fr pp pub r := rfl

theorem col5865 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5865 fr pp pub r = Specie.Machines.ColBuilder.c5865 fr pp pub r := rfl

theorem col5866 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5866 fr pp pub r = Specie.Machines.ColBuilder.c5866 fr pp pub r := rfl

theorem col5867 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5867 fr pp pub r = Specie.Machines.ColBuilder.c5867 fr pp pub r := rfl

theorem col5868 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5868 fr pp pub r = Specie.Machines.ColBuilder.c5868 fr pp pub r := rfl

theorem col5869 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5869 fr pp pub r = Specie.Machines.ColBuilder.c5869 fr pp pub r := rfl

theorem col5870 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5870 fr pp pub r = Specie.Machines.ColBuilder.c5870 fr pp pub r := rfl

theorem col5871 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5871 fr pp pub r = Specie.Machines.ColBuilder.c5871 fr pp pub r := rfl

theorem col5872 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5872 fr pp pub r = Specie.Machines.ColBuilder.c5872 fr pp pub r := rfl

theorem col5873 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5873 fr pp pub r = Specie.Machines.ColBuilder.c5873 fr pp pub r := rfl

theorem col5874 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5874 fr pp pub r = Specie.Machines.ColBuilder.c5874 fr pp pub r := rfl

theorem col5875 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5875 fr pp pub r = Specie.Machines.ColBuilder.c5875 fr pp pub r := rfl

theorem col5876 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5876 fr pp pub r = Specie.Machines.ColBuilder.c5876 fr pp pub r := rfl

theorem col5877 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5877 fr pp pub r = Specie.Machines.ColBuilder.c5877 fr pp pub r := rfl

theorem col5878 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5878 fr pp pub r = Specie.Machines.ColBuilder.c5878 fr pp pub r := rfl

theorem col5879 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5879 fr pp pub r = Specie.Machines.ColBuilder.c5879 fr pp pub r := rfl

theorem col5880 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5880 fr pp pub r = Specie.Machines.ColBuilder.c5880 fr pp pub r := rfl

theorem col5881 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5881 fr pp pub r = Specie.Machines.ColBuilder.c5881 fr pp pub r := rfl

theorem col5882 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5882 fr pp pub r = Specie.Machines.ColBuilder.c5882 fr pp pub r := rfl

theorem col5883 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5883 fr pp pub r = Specie.Machines.ColBuilder.c5883 fr pp pub r := rfl

theorem col5884 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5884 fr pp pub r = Specie.Machines.ColBuilder.c5884 fr pp pub r := rfl

theorem col5885 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5885 fr pp pub r = Specie.Machines.ColBuilder.c5885 fr pp pub r := rfl

theorem col5886 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5886 fr pp pub r = Specie.Machines.ColBuilder.c5886 fr pp pub r := rfl

theorem col5887 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5887 fr pp pub r = Specie.Machines.ColBuilder.c5887 fr pp pub r := rfl

theorem col5888 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5888 fr pp pub r = Specie.Machines.ColBuilder.c5888 fr pp pub r := rfl

theorem col5889 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5889 fr pp pub r = Specie.Machines.ColBuilder.c5889 fr pp pub r := rfl

theorem col5890 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5890 fr pp pub r = Specie.Machines.ColBuilder.c5890 fr pp pub r := rfl

theorem col5891 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5891 fr pp pub r = Specie.Machines.ColBuilder.c5891 fr pp pub r := rfl

theorem col5892 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5892 fr pp pub r = Specie.Machines.ColBuilder.c5892 fr pp pub r := rfl

theorem col5893 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5893 fr pp pub r = Specie.Machines.ColBuilder.c5893 fr pp pub r := rfl

theorem col5894 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5894 fr pp pub r = Specie.Machines.ColBuilder.c5894 fr pp pub r := rfl

theorem col5895 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5895 fr pp pub r = Specie.Machines.ColBuilder.c5895 fr pp pub r := rfl

theorem col5896 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5896 fr pp pub r = Specie.Machines.ColBuilder.c5896 fr pp pub r := rfl

theorem col5897 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5897 fr pp pub r = Specie.Machines.ColBuilder.c5897 fr pp pub r := rfl

theorem col5898 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5898 fr pp pub r = Specie.Machines.ColBuilder.c5898 fr pp pub r := rfl

theorem col5899 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5899 fr pp pub r = Specie.Machines.ColBuilder.c5899 fr pp pub r := rfl

theorem col5900 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5900 fr pp pub r = Specie.Machines.ColBuilder.c5900 fr pp pub r := rfl

theorem col5901 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5901 fr pp pub r = Specie.Machines.ColBuilder.c5901 fr pp pub r := rfl

theorem col5902 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5902 fr pp pub r = Specie.Machines.ColBuilder.c5902 fr pp pub r := rfl

theorem col5903 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5903 fr pp pub r = Specie.Machines.ColBuilder.c5903 fr pp pub r := rfl

theorem col5904 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5904 fr pp pub r = Specie.Machines.ColBuilder.c5904 fr pp pub r := rfl

theorem col5905 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5905 fr pp pub r = Specie.Machines.ColBuilder.c5905 fr pp pub r := rfl

theorem col5906 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5906 fr pp pub r = Specie.Machines.ColBuilder.c5906 fr pp pub r := rfl

theorem col5907 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5907 fr pp pub r = Specie.Machines.ColBuilder.c5907 fr pp pub r := rfl

theorem col5908 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5908 fr pp pub r = Specie.Machines.ColBuilder.c5908 fr pp pub r := rfl

theorem col5909 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5909 fr pp pub r = Specie.Machines.ColBuilder.c5909 fr pp pub r := rfl

theorem col5910 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5910 fr pp pub r = Specie.Machines.ColBuilder.c5910 fr pp pub r := rfl

theorem col5911 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5911 fr pp pub r = Specie.Machines.ColBuilder.c5911 fr pp pub r := rfl

theorem col5912 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5912 fr pp pub r = Specie.Machines.ColBuilder.c5912 fr pp pub r := rfl

theorem col5913 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5913 fr pp pub r = Specie.Machines.ColBuilder.c5913 fr pp pub r := rfl

theorem col5914 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5914 fr pp pub r = Specie.Machines.ColBuilder.c5914 fr pp pub r := rfl

theorem col5915 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5915 fr pp pub r = Specie.Machines.ColBuilder.c5915 fr pp pub r := rfl

theorem col5916 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5916 fr pp pub r = Specie.Machines.ColBuilder.c5916 fr pp pub r := rfl

theorem col5917 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5917 fr pp pub r = Specie.Machines.ColBuilder.c5917 fr pp pub r := rfl

theorem col5918 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5918 fr pp pub r = Specie.Machines.ColBuilder.c5918 fr pp pub r := rfl

theorem col5919 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5919 fr pp pub r = Specie.Machines.ColBuilder.c5919 fr pp pub r := rfl

theorem col5920 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5920 fr pp pub r = Specie.Machines.ColBuilder.c5920 fr pp pub r := rfl

theorem col5921 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5921 fr pp pub r = Specie.Machines.ColBuilder.c5921 fr pp pub r := rfl

theorem col5922 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5922 fr pp pub r = Specie.Machines.ColBuilder.c5922 fr pp pub r := rfl

theorem col5923 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5923 fr pp pub r = Specie.Machines.ColBuilder.c5923 fr pp pub r := rfl

theorem col5924 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5924 fr pp pub r = Specie.Machines.ColBuilder.c5924 fr pp pub r := rfl

theorem col5925 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5925 fr pp pub r = Specie.Machines.ColBuilder.c5925 fr pp pub r := rfl

theorem col5926 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5926 fr pp pub r = Specie.Machines.ColBuilder.c5926 fr pp pub r := rfl

theorem col5927 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5927 fr pp pub r = Specie.Machines.ColBuilder.c5927 fr pp pub r := rfl

theorem col5928 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5928 fr pp pub r = Specie.Machines.ColBuilder.c5928 fr pp pub r := rfl

theorem col5929 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5929 fr pp pub r = Specie.Machines.ColBuilder.c5929 fr pp pub r := rfl

theorem col5930 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5930 fr pp pub r = Specie.Machines.ColBuilder.c5930 fr pp pub r := rfl

theorem col5931 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5931 fr pp pub r = Specie.Machines.ColBuilder.c5931 fr pp pub r := rfl

theorem col5932 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5932 fr pp pub r = Specie.Machines.ColBuilder.c5932 fr pp pub r := rfl

theorem col5933 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5933 fr pp pub r = Specie.Machines.ColBuilder.c5933 fr pp pub r := rfl

theorem col5934 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5934 fr pp pub r = Specie.Machines.ColBuilder.c5934 fr pp pub r := rfl

theorem col5935 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5935 fr pp pub r = Specie.Machines.ColBuilder.c5935 fr pp pub r := rfl

theorem col5936 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5936 fr pp pub r = Specie.Machines.ColBuilder.c5936 fr pp pub r := rfl

theorem col5937 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5937 fr pp pub r = Specie.Machines.ColBuilder.c5937 fr pp pub r := rfl

theorem col5938 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5938 fr pp pub r = Specie.Machines.ColBuilder.c5938 fr pp pub r := rfl

theorem col5939 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5939 fr pp pub r = Specie.Machines.ColBuilder.c5939 fr pp pub r := rfl

theorem col5940 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5940 fr pp pub r = Specie.Machines.ColBuilder.c5940 fr pp pub r := rfl



theorem bits14 (v : Int) (h0 : 0 ≤ v) (h1 : v < 16384) : 0 + (v / 1 % 2) * 1 + (v / 2 % 2) * 2 + (v / 4 % 2) * 4 + (v / 8 % 2) * 8 + (v / 16 % 2) * 16 + (v / 32 % 2) * 32 + (v / 64 % 2) * 64 + (v / 128 % 2) * 128 + (v / 256 % 2) * 256 + (v / 512 % 2) * 512 + (v / 1024 % 2) * 1024 + (v / 2048 % 2) * 2048 + (v / 4096 % 2) * 4096 + (v / 8192 % 2) * 8192 = v := by omega

theorem bits15 (v : Int) (h0 : 0 ≤ v) (h1 : v < 32768) : 0 + (v / 1 % 2) * 1 + (v / 2 % 2) * 2 + (v / 4 % 2) * 4 + (v / 8 % 2) * 8 + (v / 16 % 2) * 16 + (v / 32 % 2) * 32 + (v / 64 % 2) * 64 + (v / 128 % 2) * 128 + (v / 256 % 2) * 256 + (v / 512 % 2) * 512 + (v / 1024 % 2) * 1024 + (v / 2048 % 2) * 2048 + (v / 4096 % 2) * 4096 + (v / 8192 % 2) * 8192 + (v / 16384 % 2) * 16384 = v := by omega


end Specie.Block.SecCols
