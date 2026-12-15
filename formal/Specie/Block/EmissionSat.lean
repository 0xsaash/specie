import Specie.Gen.ExtractedEmission
import Specie.Machines.ConstructProbe

/-!
The six height-only emission gates, satisfied on the constructed trace.

The era one-hot (columns 5766..5792), the post-halving flag (5793), the within-era offset bits
(5794..5829) and the borrow comparison against the last-halving height (5830..5863) are builder
functions of the two public height limbs alone. Each gate is therefore arithmetic on the height
`ht` once `pub 118 = ht % 65536` and `pub 119 = ht / 65536`. The bound `ht < 2^32` keeps the high
limb a 16-bit number, which the borrow bits need to reconstruct `pub 119 - 86 - borrow`.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.EmissionSat

open Specie.Machines.ColBuilder (col)

theorem col5766 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5766 fr pp pub r = Specie.Machines.ColBuilder.c5766 fr pp pub r := rfl
theorem col5767 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5767 fr pp pub r = Specie.Machines.ColBuilder.c5767 fr pp pub r := rfl
theorem col5768 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5768 fr pp pub r = Specie.Machines.ColBuilder.c5768 fr pp pub r := rfl
theorem col5769 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5769 fr pp pub r = Specie.Machines.ColBuilder.c5769 fr pp pub r := rfl
theorem col5770 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5770 fr pp pub r = Specie.Machines.ColBuilder.c5770 fr pp pub r := rfl
theorem col5771 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5771 fr pp pub r = Specie.Machines.ColBuilder.c5771 fr pp pub r := rfl
theorem col5772 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5772 fr pp pub r = Specie.Machines.ColBuilder.c5772 fr pp pub r := rfl
theorem col5773 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5773 fr pp pub r = Specie.Machines.ColBuilder.c5773 fr pp pub r := rfl
theorem col5774 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5774 fr pp pub r = Specie.Machines.ColBuilder.c5774 fr pp pub r := rfl
theorem col5775 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5775 fr pp pub r = Specie.Machines.ColBuilder.c5775 fr pp pub r := rfl
theorem col5776 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5776 fr pp pub r = Specie.Machines.ColBuilder.c5776 fr pp pub r := rfl
theorem col5777 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5777 fr pp pub r = Specie.Machines.ColBuilder.c5777 fr pp pub r := rfl
theorem col5778 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5778 fr pp pub r = Specie.Machines.ColBuilder.c5778 fr pp pub r := rfl
theorem col5779 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5779 fr pp pub r = Specie.Machines.ColBuilder.c5779 fr pp pub r := rfl
theorem col5780 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5780 fr pp pub r = Specie.Machines.ColBuilder.c5780 fr pp pub r := rfl
theorem col5781 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5781 fr pp pub r = Specie.Machines.ColBuilder.c5781 fr pp pub r := rfl
theorem col5782 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5782 fr pp pub r = Specie.Machines.ColBuilder.c5782 fr pp pub r := rfl
theorem col5783 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5783 fr pp pub r = Specie.Machines.ColBuilder.c5783 fr pp pub r := rfl
theorem col5784 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5784 fr pp pub r = Specie.Machines.ColBuilder.c5784 fr pp pub r := rfl
theorem col5785 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5785 fr pp pub r = Specie.Machines.ColBuilder.c5785 fr pp pub r := rfl
theorem col5786 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5786 fr pp pub r = Specie.Machines.ColBuilder.c5786 fr pp pub r := rfl
theorem col5787 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5787 fr pp pub r = Specie.Machines.ColBuilder.c5787 fr pp pub r := rfl
theorem col5788 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5788 fr pp pub r = Specie.Machines.ColBuilder.c5788 fr pp pub r := rfl
theorem col5789 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5789 fr pp pub r = Specie.Machines.ColBuilder.c5789 fr pp pub r := rfl
theorem col5790 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5790 fr pp pub r = Specie.Machines.ColBuilder.c5790 fr pp pub r := rfl
theorem col5791 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5791 fr pp pub r = Specie.Machines.ColBuilder.c5791 fr pp pub r := rfl
theorem col5792 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5792 fr pp pub r = Specie.Machines.ColBuilder.c5792 fr pp pub r := rfl
theorem col5793 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5793 fr pp pub r = Specie.Machines.ColBuilder.c5793 fr pp pub r := rfl
theorem col5794 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5794 fr pp pub r = Specie.Machines.ColBuilder.c5794 fr pp pub r := rfl
theorem col5795 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5795 fr pp pub r = Specie.Machines.ColBuilder.c5795 fr pp pub r := rfl
theorem col5796 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5796 fr pp pub r = Specie.Machines.ColBuilder.c5796 fr pp pub r := rfl
theorem col5797 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5797 fr pp pub r = Specie.Machines.ColBuilder.c5797 fr pp pub r := rfl
theorem col5798 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5798 fr pp pub r = Specie.Machines.ColBuilder.c5798 fr pp pub r := rfl
theorem col5799 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5799 fr pp pub r = Specie.Machines.ColBuilder.c5799 fr pp pub r := rfl
theorem col5800 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5800 fr pp pub r = Specie.Machines.ColBuilder.c5800 fr pp pub r := rfl
theorem col5801 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5801 fr pp pub r = Specie.Machines.ColBuilder.c5801 fr pp pub r := rfl
theorem col5802 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5802 fr pp pub r = Specie.Machines.ColBuilder.c5802 fr pp pub r := rfl
theorem col5803 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5803 fr pp pub r = Specie.Machines.ColBuilder.c5803 fr pp pub r := rfl
theorem col5804 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5804 fr pp pub r = Specie.Machines.ColBuilder.c5804 fr pp pub r := rfl
theorem col5805 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5805 fr pp pub r = Specie.Machines.ColBuilder.c5805 fr pp pub r := rfl
theorem col5806 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5806 fr pp pub r = Specie.Machines.ColBuilder.c5806 fr pp pub r := rfl
theorem col5807 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5807 fr pp pub r = Specie.Machines.ColBuilder.c5807 fr pp pub r := rfl
theorem col5808 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5808 fr pp pub r = Specie.Machines.ColBuilder.c5808 fr pp pub r := rfl
theorem col5809 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5809 fr pp pub r = Specie.Machines.ColBuilder.c5809 fr pp pub r := rfl
theorem col5810 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5810 fr pp pub r = Specie.Machines.ColBuilder.c5810 fr pp pub r := rfl
theorem col5811 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5811 fr pp pub r = Specie.Machines.ColBuilder.c5811 fr pp pub r := rfl
theorem col5812 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5812 fr pp pub r = Specie.Machines.ColBuilder.c5812 fr pp pub r := rfl
theorem col5813 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5813 fr pp pub r = Specie.Machines.ColBuilder.c5813 fr pp pub r := rfl
theorem col5814 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5814 fr pp pub r = Specie.Machines.ColBuilder.c5814 fr pp pub r := rfl
theorem col5815 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5815 fr pp pub r = Specie.Machines.ColBuilder.c5815 fr pp pub r := rfl
theorem col5816 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5816 fr pp pub r = Specie.Machines.ColBuilder.c5816 fr pp pub r := rfl
theorem col5817 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5817 fr pp pub r = Specie.Machines.ColBuilder.c5817 fr pp pub r := rfl
theorem col5818 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5818 fr pp pub r = Specie.Machines.ColBuilder.c5818 fr pp pub r := rfl
theorem col5819 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5819 fr pp pub r = Specie.Machines.ColBuilder.c5819 fr pp pub r := rfl
theorem col5820 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5820 fr pp pub r = Specie.Machines.ColBuilder.c5820 fr pp pub r := rfl
theorem col5821 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5821 fr pp pub r = Specie.Machines.ColBuilder.c5821 fr pp pub r := rfl
theorem col5822 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5822 fr pp pub r = Specie.Machines.ColBuilder.c5822 fr pp pub r := rfl
theorem col5823 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5823 fr pp pub r = Specie.Machines.ColBuilder.c5823 fr pp pub r := rfl
theorem col5824 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5824 fr pp pub r = Specie.Machines.ColBuilder.c5824 fr pp pub r := rfl
theorem col5825 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5825 fr pp pub r = Specie.Machines.ColBuilder.c5825 fr pp pub r := rfl
theorem col5826 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5826 fr pp pub r = Specie.Machines.ColBuilder.c5826 fr pp pub r := rfl
theorem col5827 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5827 fr pp pub r = Specie.Machines.ColBuilder.c5827 fr pp pub r := rfl
theorem col5828 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5828 fr pp pub r = Specie.Machines.ColBuilder.c5828 fr pp pub r := rfl
theorem col5829 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5829 fr pp pub r = Specie.Machines.ColBuilder.c5829 fr pp pub r := rfl
theorem col5830 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5830 fr pp pub r = Specie.Machines.ColBuilder.c5830 fr pp pub r := rfl
theorem col5831 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5831 fr pp pub r = Specie.Machines.ColBuilder.c5831 fr pp pub r := rfl
theorem col5832 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5832 fr pp pub r = Specie.Machines.ColBuilder.c5832 fr pp pub r := rfl
theorem col5833 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5833 fr pp pub r = Specie.Machines.ColBuilder.c5833 fr pp pub r := rfl
theorem col5834 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5834 fr pp pub r = Specie.Machines.ColBuilder.c5834 fr pp pub r := rfl
theorem col5835 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5835 fr pp pub r = Specie.Machines.ColBuilder.c5835 fr pp pub r := rfl
theorem col5836 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5836 fr pp pub r = Specie.Machines.ColBuilder.c5836 fr pp pub r := rfl
theorem col5837 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5837 fr pp pub r = Specie.Machines.ColBuilder.c5837 fr pp pub r := rfl
theorem col5838 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5838 fr pp pub r = Specie.Machines.ColBuilder.c5838 fr pp pub r := rfl
theorem col5839 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5839 fr pp pub r = Specie.Machines.ColBuilder.c5839 fr pp pub r := rfl
theorem col5840 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5840 fr pp pub r = Specie.Machines.ColBuilder.c5840 fr pp pub r := rfl
theorem col5841 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5841 fr pp pub r = Specie.Machines.ColBuilder.c5841 fr pp pub r := rfl
theorem col5842 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5842 fr pp pub r = Specie.Machines.ColBuilder.c5842 fr pp pub r := rfl
theorem col5843 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5843 fr pp pub r = Specie.Machines.ColBuilder.c5843 fr pp pub r := rfl
theorem col5844 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5844 fr pp pub r = Specie.Machines.ColBuilder.c5844 fr pp pub r := rfl
theorem col5845 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5845 fr pp pub r = Specie.Machines.ColBuilder.c5845 fr pp pub r := rfl
theorem col5846 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5846 fr pp pub r = Specie.Machines.ColBuilder.c5846 fr pp pub r := rfl
theorem col5847 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5847 fr pp pub r = Specie.Machines.ColBuilder.c5847 fr pp pub r := rfl
theorem col5848 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5848 fr pp pub r = Specie.Machines.ColBuilder.c5848 fr pp pub r := rfl
theorem col5849 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5849 fr pp pub r = Specie.Machines.ColBuilder.c5849 fr pp pub r := rfl
theorem col5850 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5850 fr pp pub r = Specie.Machines.ColBuilder.c5850 fr pp pub r := rfl
theorem col5851 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5851 fr pp pub r = Specie.Machines.ColBuilder.c5851 fr pp pub r := rfl
theorem col5852 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5852 fr pp pub r = Specie.Machines.ColBuilder.c5852 fr pp pub r := rfl
theorem col5853 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5853 fr pp pub r = Specie.Machines.ColBuilder.c5853 fr pp pub r := rfl
theorem col5854 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5854 fr pp pub r = Specie.Machines.ColBuilder.c5854 fr pp pub r := rfl
theorem col5855 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5855 fr pp pub r = Specie.Machines.ColBuilder.c5855 fr pp pub r := rfl
theorem col5856 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5856 fr pp pub r = Specie.Machines.ColBuilder.c5856 fr pp pub r := rfl
theorem col5857 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5857 fr pp pub r = Specie.Machines.ColBuilder.c5857 fr pp pub r := rfl
theorem col5858 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5858 fr pp pub r = Specie.Machines.ColBuilder.c5858 fr pp pub r := rfl
theorem col5859 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5859 fr pp pub r = Specie.Machines.ColBuilder.c5859 fr pp pub r := rfl
theorem col5860 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5860 fr pp pub r = Specie.Machines.ColBuilder.c5860 fr pp pub r := rfl
theorem col5861 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5861 fr pp pub r = Specie.Machines.ColBuilder.c5861 fr pp pub r := rfl
theorem col5862 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5862 fr pp pub r = Specie.Machines.ColBuilder.c5862 fr pp pub r := rfl
theorem col5863 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5863 fr pp pub r = Specie.Machines.ColBuilder.c5863 fr pp pub r := rfl

theorem bits18 (v : Int) (h0 : 0 ≤ v) (h1 : v < 262144) :
    ((v / 1) % 2) * 1 + ((v / 2) % 2) * 2 + ((v / 4) % 2) * 4 + ((v / 8) % 2) * 8 + ((v / 16) % 2) * 16 + ((v / 32) % 2) * 32 + ((v / 64) % 2) * 64 + ((v / 128) % 2) * 128 + ((v / 256) % 2) * 256 + ((v / 512) % 2) * 512 + ((v / 1024) % 2) * 1024 + ((v / 2048) % 2) * 2048 + ((v / 4096) % 2) * 4096 + ((v / 8192) % 2) * 8192 + ((v / 16384) % 2) * 16384 + ((v / 32768) % 2) * 32768 + ((v / 65536) % 2) * 65536 + ((v / 131072) % 2) * 131072 = v := by omega

theorem emission_height_sat {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (ht : Int)
    (hht : 0 ≤ ht) (hmax : ht ≤ 4294967295) (hpub : pub 118 = ht % 65536 ∧ pub 119 = ht / 65536) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub)
      [Specie.Extracted.Emission.ogc0, Specie.Extracted.Emission.ogc1, Specie.Extracted.Emission.ogc2, Specie.Extracted.Emission.ogc32,
       Specie.Extracted.Emission.ogc33, Specie.Extracted.Emission.ogc35] := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  have h1 : pub 118 + 65536 * pub 119 = ht := by omega
  have h2 : pub 118 + pub 119 * 65536 = ht := by omega
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · intro r hr
    simp only [Specie.Extracted.Emission.ogc0, mc, hP, col5766, col5767, col5768, col5769, col5770, col5771, col5772, col5773, col5774, col5775, col5776, col5777, col5778, col5779, col5780, col5781, col5782, col5783, col5784, col5785, col5786, col5787, col5788, col5789, col5790, col5791, col5792, col5793, col5794, col5795, col5796, col5797, col5798, col5799, col5800, col5801, col5802, col5803, col5804, col5805, col5806, col5807, col5808, col5809, col5810, col5811, col5812, col5813, col5814, col5815, col5816, col5817, col5818, col5819, col5820, col5821, col5822, col5823, col5824, col5825, col5826, col5827, col5828, col5829, col5830, col5831, col5832, col5833, col5834, col5835, col5836, col5837, col5838, col5839, col5840, col5841, col5842, col5843, col5844, col5845, col5846, col5847, col5848, col5849, col5850, col5851, col5852, col5853, col5854, col5855, col5856, col5857, col5858, col5859, col5860, col5861, col5862, col5863, Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, Specie.Machines.ColBuilder.c5794, Specie.Machines.ColBuilder.c5795, Specie.Machines.ColBuilder.c5796, Specie.Machines.ColBuilder.c5797, Specie.Machines.ColBuilder.c5798, Specie.Machines.ColBuilder.c5799, Specie.Machines.ColBuilder.c5800, Specie.Machines.ColBuilder.c5801, Specie.Machines.ColBuilder.c5802, Specie.Machines.ColBuilder.c5803, Specie.Machines.ColBuilder.c5804, Specie.Machines.ColBuilder.c5805, Specie.Machines.ColBuilder.c5806, Specie.Machines.ColBuilder.c5807, Specie.Machines.ColBuilder.c5808, Specie.Machines.ColBuilder.c5809, Specie.Machines.ColBuilder.c5810, Specie.Machines.ColBuilder.c5811, Specie.Machines.ColBuilder.c5812, Specie.Machines.ColBuilder.c5813, Specie.Machines.ColBuilder.c5814, Specie.Machines.ColBuilder.c5815, Specie.Machines.ColBuilder.c5816, Specie.Machines.ColBuilder.c5817, Specie.Machines.ColBuilder.c5818, Specie.Machines.ColBuilder.c5819, Specie.Machines.ColBuilder.c5820, Specie.Machines.ColBuilder.c5821, Specie.Machines.ColBuilder.c5822, Specie.Machines.ColBuilder.c5823, Specie.Machines.ColBuilder.c5824, Specie.Machines.ColBuilder.c5825, Specie.Machines.ColBuilder.c5826, Specie.Machines.ColBuilder.c5827, Specie.Machines.ColBuilder.c5828, Specie.Machines.ColBuilder.c5829, Specie.Machines.ColBuilder.c5830, Specie.Machines.ColBuilder.c5831, Specie.Machines.ColBuilder.c5832, Specie.Machines.ColBuilder.c5833, Specie.Machines.ColBuilder.c5834, Specie.Machines.ColBuilder.c5835, Specie.Machines.ColBuilder.c5836, Specie.Machines.ColBuilder.c5837, Specie.Machines.ColBuilder.c5838, Specie.Machines.ColBuilder.c5839, Specie.Machines.ColBuilder.c5840, Specie.Machines.ColBuilder.c5841, Specie.Machines.ColBuilder.c5842, Specie.Machines.ColBuilder.c5843, Specie.Machines.ColBuilder.c5844, Specie.Machines.ColBuilder.c5845, Specie.Machines.ColBuilder.c5846, Specie.Machines.ColBuilder.c5847, Specie.Machines.ColBuilder.c5848, Specie.Machines.ColBuilder.c5849, Specie.Machines.ColBuilder.c5850, Specie.Machines.ColBuilder.c5851, Specie.Machines.ColBuilder.c5852, Specie.Machines.ColBuilder.c5853, Specie.Machines.ColBuilder.c5854, Specie.Machines.ColBuilder.c5855, Specie.Machines.ColBuilder.c5856, Specie.Machines.ColBuilder.c5857, Specie.Machines.ColBuilder.c5858, Specie.Machines.ColBuilder.c5859, Specie.Machines.ColBuilder.c5860, Specie.Machines.ColBuilder.c5861, Specie.Machines.ColBuilder.c5862, Specie.Machines.ColBuilder.c5863, h1, h2]
    by_cases hlt : ht < 5670000
    · rw [if_pos hlt]
      obtain ⟨q, hq⟩ : ∃ q, q = ht / 210000 := ⟨_, rfl⟩
      have hq0 : 0 ≤ q := by omega
      have hq1 : q ≤ 26 := by omega
      rw [← hq]
      interval_cases q <;> simp
    · rw [if_neg hlt]
      have n0 : ht / 210000 ≠ 0 := by omega
      have n1 : ht / 210000 ≠ 1 := by omega
      have n2 : ht / 210000 ≠ 2 := by omega
      have n3 : ht / 210000 ≠ 3 := by omega
      have n4 : ht / 210000 ≠ 4 := by omega
      have n5 : ht / 210000 ≠ 5 := by omega
      have n6 : ht / 210000 ≠ 6 := by omega
      have n7 : ht / 210000 ≠ 7 := by omega
      have n8 : ht / 210000 ≠ 8 := by omega
      have n9 : ht / 210000 ≠ 9 := by omega
      have n10 : ht / 210000 ≠ 10 := by omega
      have n11 : ht / 210000 ≠ 11 := by omega
      have n12 : ht / 210000 ≠ 12 := by omega
      have n13 : ht / 210000 ≠ 13 := by omega
      have n14 : ht / 210000 ≠ 14 := by omega
      have n15 : ht / 210000 ≠ 15 := by omega
      have n16 : ht / 210000 ≠ 16 := by omega
      have n17 : ht / 210000 ≠ 17 := by omega
      have n18 : ht / 210000 ≠ 18 := by omega
      have n19 : ht / 210000 ≠ 19 := by omega
      have n20 : ht / 210000 ≠ 20 := by omega
      have n21 : ht / 210000 ≠ 21 := by omega
      have n22 : ht / 210000 ≠ 22 := by omega
      have n23 : ht / 210000 ≠ 23 := by omega
      have n24 : ht / 210000 ≠ 24 := by omega
      have n25 : ht / 210000 ≠ 25 := by omega
      have n26 : ht / 210000 ≠ 26 := by omega
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, if_false]
      simp
  · intro r hr
    simp only [Specie.Extracted.Emission.ogc1, mc, hP, col5766, col5767, col5768, col5769, col5770, col5771, col5772, col5773, col5774, col5775, col5776, col5777, col5778, col5779, col5780, col5781, col5782, col5783, col5784, col5785, col5786, col5787, col5788, col5789, col5790, col5791, col5792, col5793, col5794, col5795, col5796, col5797, col5798, col5799, col5800, col5801, col5802, col5803, col5804, col5805, col5806, col5807, col5808, col5809, col5810, col5811, col5812, col5813, col5814, col5815, col5816, col5817, col5818, col5819, col5820, col5821, col5822, col5823, col5824, col5825, col5826, col5827, col5828, col5829, col5830, col5831, col5832, col5833, col5834, col5835, col5836, col5837, col5838, col5839, col5840, col5841, col5842, col5843, col5844, col5845, col5846, col5847, col5848, col5849, col5850, col5851, col5852, col5853, col5854, col5855, col5856, col5857, col5858, col5859, col5860, col5861, col5862, col5863, Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, Specie.Machines.ColBuilder.c5794, Specie.Machines.ColBuilder.c5795, Specie.Machines.ColBuilder.c5796, Specie.Machines.ColBuilder.c5797, Specie.Machines.ColBuilder.c5798, Specie.Machines.ColBuilder.c5799, Specie.Machines.ColBuilder.c5800, Specie.Machines.ColBuilder.c5801, Specie.Machines.ColBuilder.c5802, Specie.Machines.ColBuilder.c5803, Specie.Machines.ColBuilder.c5804, Specie.Machines.ColBuilder.c5805, Specie.Machines.ColBuilder.c5806, Specie.Machines.ColBuilder.c5807, Specie.Machines.ColBuilder.c5808, Specie.Machines.ColBuilder.c5809, Specie.Machines.ColBuilder.c5810, Specie.Machines.ColBuilder.c5811, Specie.Machines.ColBuilder.c5812, Specie.Machines.ColBuilder.c5813, Specie.Machines.ColBuilder.c5814, Specie.Machines.ColBuilder.c5815, Specie.Machines.ColBuilder.c5816, Specie.Machines.ColBuilder.c5817, Specie.Machines.ColBuilder.c5818, Specie.Machines.ColBuilder.c5819, Specie.Machines.ColBuilder.c5820, Specie.Machines.ColBuilder.c5821, Specie.Machines.ColBuilder.c5822, Specie.Machines.ColBuilder.c5823, Specie.Machines.ColBuilder.c5824, Specie.Machines.ColBuilder.c5825, Specie.Machines.ColBuilder.c5826, Specie.Machines.ColBuilder.c5827, Specie.Machines.ColBuilder.c5828, Specie.Machines.ColBuilder.c5829, Specie.Machines.ColBuilder.c5830, Specie.Machines.ColBuilder.c5831, Specie.Machines.ColBuilder.c5832, Specie.Machines.ColBuilder.c5833, Specie.Machines.ColBuilder.c5834, Specie.Machines.ColBuilder.c5835, Specie.Machines.ColBuilder.c5836, Specie.Machines.ColBuilder.c5837, Specie.Machines.ColBuilder.c5838, Specie.Machines.ColBuilder.c5839, Specie.Machines.ColBuilder.c5840, Specie.Machines.ColBuilder.c5841, Specie.Machines.ColBuilder.c5842, Specie.Machines.ColBuilder.c5843, Specie.Machines.ColBuilder.c5844, Specie.Machines.ColBuilder.c5845, Specie.Machines.ColBuilder.c5846, Specie.Machines.ColBuilder.c5847, Specie.Machines.ColBuilder.c5848, Specie.Machines.ColBuilder.c5849, Specie.Machines.ColBuilder.c5850, Specie.Machines.ColBuilder.c5851, Specie.Machines.ColBuilder.c5852, Specie.Machines.ColBuilder.c5853, Specie.Machines.ColBuilder.c5854, Specie.Machines.ColBuilder.c5855, Specie.Machines.ColBuilder.c5856, Specie.Machines.ColBuilder.c5857, Specie.Machines.ColBuilder.c5858, Specie.Machines.ColBuilder.c5859, Specie.Machines.ColBuilder.c5860, Specie.Machines.ColBuilder.c5861, Specie.Machines.ColBuilder.c5862, Specie.Machines.ColBuilder.c5863, h1, h2]
    by_cases hlt : ht < 5670000
    · rw [if_pos hlt]
      simp only [if_pos hlt]
      have a := bits18 (ht % 210000) (by omega) (by omega)
      have b := bits18 (209999 - ht % 210000) (by omega) (by omega)
      omega
    · rw [if_neg hlt]; simp
  · intro r hr
    simp only [Specie.Extracted.Emission.ogc2, mc, hP, col5766, col5767, col5768, col5769, col5770, col5771, col5772, col5773, col5774, col5775, col5776, col5777, col5778, col5779, col5780, col5781, col5782, col5783, col5784, col5785, col5786, col5787, col5788, col5789, col5790, col5791, col5792, col5793, col5794, col5795, col5796, col5797, col5798, col5799, col5800, col5801, col5802, col5803, col5804, col5805, col5806, col5807, col5808, col5809, col5810, col5811, col5812, col5813, col5814, col5815, col5816, col5817, col5818, col5819, col5820, col5821, col5822, col5823, col5824, col5825, col5826, col5827, col5828, col5829, col5830, col5831, col5832, col5833, col5834, col5835, col5836, col5837, col5838, col5839, col5840, col5841, col5842, col5843, col5844, col5845, col5846, col5847, col5848, col5849, col5850, col5851, col5852, col5853, col5854, col5855, col5856, col5857, col5858, col5859, col5860, col5861, col5862, col5863, Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, Specie.Machines.ColBuilder.c5794, Specie.Machines.ColBuilder.c5795, Specie.Machines.ColBuilder.c5796, Specie.Machines.ColBuilder.c5797, Specie.Machines.ColBuilder.c5798, Specie.Machines.ColBuilder.c5799, Specie.Machines.ColBuilder.c5800, Specie.Machines.ColBuilder.c5801, Specie.Machines.ColBuilder.c5802, Specie.Machines.ColBuilder.c5803, Specie.Machines.ColBuilder.c5804, Specie.Machines.ColBuilder.c5805, Specie.Machines.ColBuilder.c5806, Specie.Machines.ColBuilder.c5807, Specie.Machines.ColBuilder.c5808, Specie.Machines.ColBuilder.c5809, Specie.Machines.ColBuilder.c5810, Specie.Machines.ColBuilder.c5811, Specie.Machines.ColBuilder.c5812, Specie.Machines.ColBuilder.c5813, Specie.Machines.ColBuilder.c5814, Specie.Machines.ColBuilder.c5815, Specie.Machines.ColBuilder.c5816, Specie.Machines.ColBuilder.c5817, Specie.Machines.ColBuilder.c5818, Specie.Machines.ColBuilder.c5819, Specie.Machines.ColBuilder.c5820, Specie.Machines.ColBuilder.c5821, Specie.Machines.ColBuilder.c5822, Specie.Machines.ColBuilder.c5823, Specie.Machines.ColBuilder.c5824, Specie.Machines.ColBuilder.c5825, Specie.Machines.ColBuilder.c5826, Specie.Machines.ColBuilder.c5827, Specie.Machines.ColBuilder.c5828, Specie.Machines.ColBuilder.c5829, Specie.Machines.ColBuilder.c5830, Specie.Machines.ColBuilder.c5831, Specie.Machines.ColBuilder.c5832, Specie.Machines.ColBuilder.c5833, Specie.Machines.ColBuilder.c5834, Specie.Machines.ColBuilder.c5835, Specie.Machines.ColBuilder.c5836, Specie.Machines.ColBuilder.c5837, Specie.Machines.ColBuilder.c5838, Specie.Machines.ColBuilder.c5839, Specie.Machines.ColBuilder.c5840, Specie.Machines.ColBuilder.c5841, Specie.Machines.ColBuilder.c5842, Specie.Machines.ColBuilder.c5843, Specie.Machines.ColBuilder.c5844, Specie.Machines.ColBuilder.c5845, Specie.Machines.ColBuilder.c5846, Specie.Machines.ColBuilder.c5847, Specie.Machines.ColBuilder.c5848, Specie.Machines.ColBuilder.c5849, Specie.Machines.ColBuilder.c5850, Specie.Machines.ColBuilder.c5851, Specie.Machines.ColBuilder.c5852, Specie.Machines.ColBuilder.c5853, Specie.Machines.ColBuilder.c5854, Specie.Machines.ColBuilder.c5855, Specie.Machines.ColBuilder.c5856, Specie.Machines.ColBuilder.c5857, Specie.Machines.ColBuilder.c5858, Specie.Machines.ColBuilder.c5859, Specie.Machines.ColBuilder.c5860, Specie.Machines.ColBuilder.c5861, Specie.Machines.ColBuilder.c5862, Specie.Machines.ColBuilder.c5863, h1, h2]
    by_cases hlt : ht < 5670000
    · rw [if_pos hlt]
      simp only [if_pos hlt]
      obtain ⟨q, hq⟩ : ∃ q, q = ht / 210000 := ⟨_, rfl⟩
      have hq0 : 0 ≤ q := by omega
      have hq1 : q ≤ 26 := by omega
      rw [← hq]
      have a := bits18 (ht % 210000) (by omega) (by omega)
      interval_cases q <;> simp only [Int.reduceEq, ↓reduceIte] <;> omega
    · rw [if_neg hlt]; simp
  · intro r hr
    simp only [Specie.Extracted.Emission.ogc32, Specie.Machines.ColBuilder.guardedMul_apply, mc, hP, col5766, col5767, col5768, col5769, col5770, col5771, col5772, col5773, col5774, col5775, col5776, col5777, col5778, col5779, col5780, col5781, col5782, col5783, col5784, col5785, col5786, col5787, col5788, col5789, col5790, col5791, col5792, col5793, col5794, col5795, col5796, col5797, col5798, col5799, col5800, col5801, col5802, col5803, col5804, col5805, col5806, col5807, col5808, col5809, col5810, col5811, col5812, col5813, col5814, col5815, col5816, col5817, col5818, col5819, col5820, col5821, col5822, col5823, col5824, col5825, col5826, col5827, col5828, col5829, col5830, col5831, col5832, col5833, col5834, col5835, col5836, col5837, col5838, col5839, col5840, col5841, col5842, col5843, col5844, col5845, col5846, col5847, col5848, col5849, col5850, col5851, col5852, col5853, col5854, col5855, col5856, col5857, col5858, col5859, col5860, col5861, col5862, col5863, Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, Specie.Machines.ColBuilder.c5794, Specie.Machines.ColBuilder.c5795, Specie.Machines.ColBuilder.c5796, Specie.Machines.ColBuilder.c5797, Specie.Machines.ColBuilder.c5798, Specie.Machines.ColBuilder.c5799, Specie.Machines.ColBuilder.c5800, Specie.Machines.ColBuilder.c5801, Specie.Machines.ColBuilder.c5802, Specie.Machines.ColBuilder.c5803, Specie.Machines.ColBuilder.c5804, Specie.Machines.ColBuilder.c5805, Specie.Machines.ColBuilder.c5806, Specie.Machines.ColBuilder.c5807, Specie.Machines.ColBuilder.c5808, Specie.Machines.ColBuilder.c5809, Specie.Machines.ColBuilder.c5810, Specie.Machines.ColBuilder.c5811, Specie.Machines.ColBuilder.c5812, Specie.Machines.ColBuilder.c5813, Specie.Machines.ColBuilder.c5814, Specie.Machines.ColBuilder.c5815, Specie.Machines.ColBuilder.c5816, Specie.Machines.ColBuilder.c5817, Specie.Machines.ColBuilder.c5818, Specie.Machines.ColBuilder.c5819, Specie.Machines.ColBuilder.c5820, Specie.Machines.ColBuilder.c5821, Specie.Machines.ColBuilder.c5822, Specie.Machines.ColBuilder.c5823, Specie.Machines.ColBuilder.c5824, Specie.Machines.ColBuilder.c5825, Specie.Machines.ColBuilder.c5826, Specie.Machines.ColBuilder.c5827, Specie.Machines.ColBuilder.c5828, Specie.Machines.ColBuilder.c5829, Specie.Machines.ColBuilder.c5830, Specie.Machines.ColBuilder.c5831, Specie.Machines.ColBuilder.c5832, Specie.Machines.ColBuilder.c5833, Specie.Machines.ColBuilder.c5834, Specie.Machines.ColBuilder.c5835, Specie.Machines.ColBuilder.c5836, Specie.Machines.ColBuilder.c5837, Specie.Machines.ColBuilder.c5838, Specie.Machines.ColBuilder.c5839, Specie.Machines.ColBuilder.c5840, Specie.Machines.ColBuilder.c5841, Specie.Machines.ColBuilder.c5842, Specie.Machines.ColBuilder.c5843, Specie.Machines.ColBuilder.c5844, Specie.Machines.ColBuilder.c5845, Specie.Machines.ColBuilder.c5846, Specie.Machines.ColBuilder.c5847, Specie.Machines.ColBuilder.c5848, Specie.Machines.ColBuilder.c5849, Specie.Machines.ColBuilder.c5850, Specie.Machines.ColBuilder.c5851, Specie.Machines.ColBuilder.c5852, Specie.Machines.ColBuilder.c5853, Specie.Machines.ColBuilder.c5854, Specie.Machines.ColBuilder.c5855, Specie.Machines.ColBuilder.c5856, Specie.Machines.ColBuilder.c5857, Specie.Machines.ColBuilder.c5858, Specie.Machines.ColBuilder.c5859, Specie.Machines.ColBuilder.c5860, Specie.Machines.ColBuilder.c5861, Specie.Machines.ColBuilder.c5862, Specie.Machines.ColBuilder.c5863, h1, h2]
    by_cases hlt : ht < 5670000
    · rw [if_pos hlt]; simp
    · rw [if_neg hlt]
      split_ifs <;> omega
  · intro r hr
    simp only [Specie.Extracted.Emission.ogc33, Specie.Machines.ColBuilder.guardedMul_apply, mc, hP, col5766, col5767, col5768, col5769, col5770, col5771, col5772, col5773, col5774, col5775, col5776, col5777, col5778, col5779, col5780, col5781, col5782, col5783, col5784, col5785, col5786, col5787, col5788, col5789, col5790, col5791, col5792, col5793, col5794, col5795, col5796, col5797, col5798, col5799, col5800, col5801, col5802, col5803, col5804, col5805, col5806, col5807, col5808, col5809, col5810, col5811, col5812, col5813, col5814, col5815, col5816, col5817, col5818, col5819, col5820, col5821, col5822, col5823, col5824, col5825, col5826, col5827, col5828, col5829, col5830, col5831, col5832, col5833, col5834, col5835, col5836, col5837, col5838, col5839, col5840, col5841, col5842, col5843, col5844, col5845, col5846, col5847, col5848, col5849, col5850, col5851, col5852, col5853, col5854, col5855, col5856, col5857, col5858, col5859, col5860, col5861, col5862, col5863, Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, Specie.Machines.ColBuilder.c5794, Specie.Machines.ColBuilder.c5795, Specie.Machines.ColBuilder.c5796, Specie.Machines.ColBuilder.c5797, Specie.Machines.ColBuilder.c5798, Specie.Machines.ColBuilder.c5799, Specie.Machines.ColBuilder.c5800, Specie.Machines.ColBuilder.c5801, Specie.Machines.ColBuilder.c5802, Specie.Machines.ColBuilder.c5803, Specie.Machines.ColBuilder.c5804, Specie.Machines.ColBuilder.c5805, Specie.Machines.ColBuilder.c5806, Specie.Machines.ColBuilder.c5807, Specie.Machines.ColBuilder.c5808, Specie.Machines.ColBuilder.c5809, Specie.Machines.ColBuilder.c5810, Specie.Machines.ColBuilder.c5811, Specie.Machines.ColBuilder.c5812, Specie.Machines.ColBuilder.c5813, Specie.Machines.ColBuilder.c5814, Specie.Machines.ColBuilder.c5815, Specie.Machines.ColBuilder.c5816, Specie.Machines.ColBuilder.c5817, Specie.Machines.ColBuilder.c5818, Specie.Machines.ColBuilder.c5819, Specie.Machines.ColBuilder.c5820, Specie.Machines.ColBuilder.c5821, Specie.Machines.ColBuilder.c5822, Specie.Machines.ColBuilder.c5823, Specie.Machines.ColBuilder.c5824, Specie.Machines.ColBuilder.c5825, Specie.Machines.ColBuilder.c5826, Specie.Machines.ColBuilder.c5827, Specie.Machines.ColBuilder.c5828, Specie.Machines.ColBuilder.c5829, Specie.Machines.ColBuilder.c5830, Specie.Machines.ColBuilder.c5831, Specie.Machines.ColBuilder.c5832, Specie.Machines.ColBuilder.c5833, Specie.Machines.ColBuilder.c5834, Specie.Machines.ColBuilder.c5835, Specie.Machines.ColBuilder.c5836, Specie.Machines.ColBuilder.c5837, Specie.Machines.ColBuilder.c5838, Specie.Machines.ColBuilder.c5839, Specie.Machines.ColBuilder.c5840, Specie.Machines.ColBuilder.c5841, Specie.Machines.ColBuilder.c5842, Specie.Machines.ColBuilder.c5843, Specie.Machines.ColBuilder.c5844, Specie.Machines.ColBuilder.c5845, Specie.Machines.ColBuilder.c5846, Specie.Machines.ColBuilder.c5847, Specie.Machines.ColBuilder.c5848, Specie.Machines.ColBuilder.c5849, Specie.Machines.ColBuilder.c5850, Specie.Machines.ColBuilder.c5851, Specie.Machines.ColBuilder.c5852, Specie.Machines.ColBuilder.c5853, Specie.Machines.ColBuilder.c5854, Specie.Machines.ColBuilder.c5855, Specie.Machines.ColBuilder.c5856, Specie.Machines.ColBuilder.c5857, Specie.Machines.ColBuilder.c5858, Specie.Machines.ColBuilder.c5859, Specie.Machines.ColBuilder.c5860, Specie.Machines.ColBuilder.c5861, Specie.Machines.ColBuilder.c5862, Specie.Machines.ColBuilder.c5863, h1, h2]
    by_cases hlt : ht < 5670000
    · rw [if_pos hlt]; simp
    · rw [if_neg hlt]
      split_ifs <;> omega
  · intro r hr
    simp only [Specie.Extracted.Emission.ogc35, mc, hP, col5766, col5767, col5768, col5769, col5770, col5771, col5772, col5773, col5774, col5775, col5776, col5777, col5778, col5779, col5780, col5781, col5782, col5783, col5784, col5785, col5786, col5787, col5788, col5789, col5790, col5791, col5792, col5793, col5794, col5795, col5796, col5797, col5798, col5799, col5800, col5801, col5802, col5803, col5804, col5805, col5806, col5807, col5808, col5809, col5810, col5811, col5812, col5813, col5814, col5815, col5816, col5817, col5818, col5819, col5820, col5821, col5822, col5823, col5824, col5825, col5826, col5827, col5828, col5829, col5830, col5831, col5832, col5833, col5834, col5835, col5836, col5837, col5838, col5839, col5840, col5841, col5842, col5843, col5844, col5845, col5846, col5847, col5848, col5849, col5850, col5851, col5852, col5853, col5854, col5855, col5856, col5857, col5858, col5859, col5860, col5861, col5862, col5863, Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, Specie.Machines.ColBuilder.c5794, Specie.Machines.ColBuilder.c5795, Specie.Machines.ColBuilder.c5796, Specie.Machines.ColBuilder.c5797, Specie.Machines.ColBuilder.c5798, Specie.Machines.ColBuilder.c5799, Specie.Machines.ColBuilder.c5800, Specie.Machines.ColBuilder.c5801, Specie.Machines.ColBuilder.c5802, Specie.Machines.ColBuilder.c5803, Specie.Machines.ColBuilder.c5804, Specie.Machines.ColBuilder.c5805, Specie.Machines.ColBuilder.c5806, Specie.Machines.ColBuilder.c5807, Specie.Machines.ColBuilder.c5808, Specie.Machines.ColBuilder.c5809, Specie.Machines.ColBuilder.c5810, Specie.Machines.ColBuilder.c5811, Specie.Machines.ColBuilder.c5812, Specie.Machines.ColBuilder.c5813, Specie.Machines.ColBuilder.c5814, Specie.Machines.ColBuilder.c5815, Specie.Machines.ColBuilder.c5816, Specie.Machines.ColBuilder.c5817, Specie.Machines.ColBuilder.c5818, Specie.Machines.ColBuilder.c5819, Specie.Machines.ColBuilder.c5820, Specie.Machines.ColBuilder.c5821, Specie.Machines.ColBuilder.c5822, Specie.Machines.ColBuilder.c5823, Specie.Machines.ColBuilder.c5824, Specie.Machines.ColBuilder.c5825, Specie.Machines.ColBuilder.c5826, Specie.Machines.ColBuilder.c5827, Specie.Machines.ColBuilder.c5828, Specie.Machines.ColBuilder.c5829, Specie.Machines.ColBuilder.c5830, Specie.Machines.ColBuilder.c5831, Specie.Machines.ColBuilder.c5832, Specie.Machines.ColBuilder.c5833, Specie.Machines.ColBuilder.c5834, Specie.Machines.ColBuilder.c5835, Specie.Machines.ColBuilder.c5836, Specie.Machines.ColBuilder.c5837, Specie.Machines.ColBuilder.c5838, Specie.Machines.ColBuilder.c5839, Specie.Machines.ColBuilder.c5840, Specie.Machines.ColBuilder.c5841, Specie.Machines.ColBuilder.c5842, Specie.Machines.ColBuilder.c5843, Specie.Machines.ColBuilder.c5844, Specie.Machines.ColBuilder.c5845, Specie.Machines.ColBuilder.c5846, Specie.Machines.ColBuilder.c5847, Specie.Machines.ColBuilder.c5848, Specie.Machines.ColBuilder.c5849, Specie.Machines.ColBuilder.c5850, Specie.Machines.ColBuilder.c5851, Specie.Machines.ColBuilder.c5852, Specie.Machines.ColBuilder.c5853, Specie.Machines.ColBuilder.c5854, Specie.Machines.ColBuilder.c5855, Specie.Machines.ColBuilder.c5856, Specie.Machines.ColBuilder.c5857, Specie.Machines.ColBuilder.c5858, Specie.Machines.ColBuilder.c5859, Specie.Machines.ColBuilder.c5860, Specie.Machines.ColBuilder.c5861, Specie.Machines.ColBuilder.c5862, Specie.Machines.ColBuilder.c5863, h1, h2]
    by_cases hlt : ht < 5670000
    · rw [if_pos hlt]; simp
    · rw [if_neg hlt]
      split_ifs <;> omega

/-- The era's security-fee rate, in gate and builder coefficient form, equals one of six rates. -/
theorem era_bps (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (ht : Int) (hht : 0 ≤ ht)
    (h1 : pub 118 + 65536 * pub 119 = ht) (r : Nat) :
    ∃ bps : Int, (bps = 4 ∨ bps = 12 ∨ bps = 16 ∨ bps = 18 ∨ bps = 19 ∨ bps = 20)
      ∧ (0 + Specie.Machines.ColBuilder.c5766 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5767 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5768 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5769 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5770 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5771 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5772 fr pp pub r * 4 + Specie.Machines.ColBuilder.c5773 fr pp pub r * 12 + Specie.Machines.ColBuilder.c5774 fr pp pub r * 16 + Specie.Machines.ColBuilder.c5775 fr pp pub r * 18 + Specie.Machines.ColBuilder.c5776 fr pp pub r * 19 + Specie.Machines.ColBuilder.c5777 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5778 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5779 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5780 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5781 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5782 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5783 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5784 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5785 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5786 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5787 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5788 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5789 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5790 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5791 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5792 fr pp pub r * 20 + Specie.Machines.ColBuilder.c5793 fr pp pub r * 20) = bps ∧ (4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) = bps := by
  simp only [Specie.Machines.ColBuilder.c5766, Specie.Machines.ColBuilder.c5767, Specie.Machines.ColBuilder.c5768, Specie.Machines.ColBuilder.c5769, Specie.Machines.ColBuilder.c5770, Specie.Machines.ColBuilder.c5771, Specie.Machines.ColBuilder.c5772, Specie.Machines.ColBuilder.c5773, Specie.Machines.ColBuilder.c5774, Specie.Machines.ColBuilder.c5775, Specie.Machines.ColBuilder.c5776, Specie.Machines.ColBuilder.c5777, Specie.Machines.ColBuilder.c5778, Specie.Machines.ColBuilder.c5779, Specie.Machines.ColBuilder.c5780, Specie.Machines.ColBuilder.c5781, Specie.Machines.ColBuilder.c5782, Specie.Machines.ColBuilder.c5783, Specie.Machines.ColBuilder.c5784, Specie.Machines.ColBuilder.c5785, Specie.Machines.ColBuilder.c5786, Specie.Machines.ColBuilder.c5787, Specie.Machines.ColBuilder.c5788, Specie.Machines.ColBuilder.c5789, Specie.Machines.ColBuilder.c5790, Specie.Machines.ColBuilder.c5791, Specie.Machines.ColBuilder.c5792, Specie.Machines.ColBuilder.c5793, h1]
  by_cases hlt : ht < 5670000
  · simp only [if_pos hlt]
    obtain ⟨q, hq⟩ : ∃ q, q = ht / 210000 := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by omega
    have hq1 : q ≤ 26 := by omega
    rw [← hq]
    interval_cases q <;> simp only [Int.reduceEq, ↓reduceIte] <;> first | (refine ⟨4, ?_, ?_, ?_⟩ <;> (norm_num; done)) | (refine ⟨12, ?_, ?_, ?_⟩ <;> (norm_num; done)) | (refine ⟨16, ?_, ?_, ?_⟩ <;> (norm_num; done)) | (refine ⟨18, ?_, ?_, ?_⟩ <;> (norm_num; done)) | (refine ⟨19, ?_, ?_, ?_⟩ <;> (norm_num; done)) | (refine ⟨20, ?_, ?_, ?_⟩ <;> (norm_num; done))
  · simp only [if_neg hlt]
    have n0 : ht / 210000 ≠ 0 := by omega
    have n1 : ht / 210000 ≠ 1 := by omega
    have n2 : ht / 210000 ≠ 2 := by omega
    have n3 : ht / 210000 ≠ 3 := by omega
    have n4 : ht / 210000 ≠ 4 := by omega
    have n5 : ht / 210000 ≠ 5 := by omega
    have n6 : ht / 210000 ≠ 6 := by omega
    have n7 : ht / 210000 ≠ 7 := by omega
    have n8 : ht / 210000 ≠ 8 := by omega
    have n9 : ht / 210000 ≠ 9 := by omega
    have n10 : ht / 210000 ≠ 10 := by omega
    have n11 : ht / 210000 ≠ 11 := by omega
    have n12 : ht / 210000 ≠ 12 := by omega
    have n13 : ht / 210000 ≠ 13 := by omega
    have n14 : ht / 210000 ≠ 14 := by omega
    have n15 : ht / 210000 ≠ 15 := by omega
    have n16 : ht / 210000 ≠ 16 := by omega
    have n17 : ht / 210000 ≠ 17 := by omega
    have n18 : ht / 210000 ≠ 18 := by omega
    have n19 : ht / 210000 ≠ 19 := by omega
    have n20 : ht / 210000 ≠ 20 := by omega
    have n21 : ht / 210000 ≠ 21 := by omega
    have n22 : ht / 210000 ≠ 22 := by omega
    have n23 : ht / 210000 ≠ 23 := by omega
    have n24 : ht / 210000 ≠ 24 := by omega
    have n25 : ht / 210000 ≠ 25 := by omega
    have n26 : ht / 210000 ≠ 26 := by omega
    simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, if_false]
    (refine ⟨20, ?_, ?_, ?_⟩ <;> (norm_num; done))

end Specie.Block.EmissionSat
