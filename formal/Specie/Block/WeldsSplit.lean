-- `PubWelds` SPLIT: the 24 welds still carried (`PubWeldsRest`) and the 28 welds proved on the construction (`TxSumsWeld`, `StateWeld`).
import Specie.Machines.PubWeldSat

namespace Specie.Machines.PubWeldSat

open Specie.Trace

structure PubWeldsRest (t : Trace) : Prop where
  BatchMsg_ogc62 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7766 + (1 - t.main r 8005) * t.main r 7563 = t.pub_ 78
  BatchMsg_ogc63 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7767 + (1 - t.main r 8005) * t.main r 7564 = t.pub_ 79
  BatchMsg_ogc64 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7768 + (1 - t.main r 8005) * t.main r 7565 = t.pub_ 80
  BatchMsg_ogc65 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7769 + (1 - t.main r 8005) * t.main r 7566 = t.pub_ 81
  BatchMsg_ogc66 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7770 + (1 - t.main r 8005) * t.main r 7567 = t.pub_ 82
  BatchMsg_ogc67 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7771 + (1 - t.main r 8005) * t.main r 7568 = t.pub_ 83
  BatchMsg_ogc68 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7772 + (1 - t.main r 8005) * t.main r 7569 = t.pub_ 84
  BatchMsg_ogc69 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7773 + (1 - t.main r 8005) * t.main r 7570 = t.pub_ 85
  BatchMsg_ogc70 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7774 + (1 - t.main r 8005) * t.main r 7571 = t.pub_ 86
  BatchMsg_ogc71 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7775 + (1 - t.main r 8005) * t.main r 7572 = t.pub_ 87
  BatchMsg_ogc72 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7776 + (1 - t.main r 8005) * t.main r 7573 = t.pub_ 88
  BatchMsg_ogc73 : ∀ r, t.pp r 54 = 1 → t.main r 8005 * t.main r 7777 + (1 - t.main r 8005) * t.main r 7574 = t.pub_ 89
  Sig_ogc36 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8694 + (1 - t.main r 8005) * t.main r 8491 = t.pub_ 54
  Sig_ogc37 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8695 + (1 - t.main r 8005) * t.main r 8492 = t.pub_ 55
  Sig_ogc38 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8696 + (1 - t.main r 8005) * t.main r 8493 = t.pub_ 56
  Sig_ogc39 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8697 + (1 - t.main r 8005) * t.main r 8494 = t.pub_ 57
  Sig_ogc40 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8698 + (1 - t.main r 8005) * t.main r 8495 = t.pub_ 58
  Sig_ogc41 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8699 + (1 - t.main r 8005) * t.main r 8496 = t.pub_ 59
  Sig_ogc42 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8700 + (1 - t.main r 8005) * t.main r 8497 = t.pub_ 60
  Sig_ogc43 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8701 + (1 - t.main r 8005) * t.main r 8498 = t.pub_ 61
  Sig_ogc44 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8702 + (1 - t.main r 8005) * t.main r 8499 = t.pub_ 62
  Sig_ogc45 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8703 + (1 - t.main r 8005) * t.main r 8500 = t.pub_ 63
  Sig_ogc46 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8704 + (1 - t.main r 8005) * t.main r 8501 = t.pub_ 64
  Sig_ogc47 : ∀ r, t.pp r 62 = 1 → t.main r 8005 * t.main r 8705 + (1 - t.main r 8005) * t.main r 8502 = t.pub_ 65

/-- the full weld obligation from the carried rest and the proved `TxSums` / `StateRail` welds -/
theorem pubWelds_of_rest (t : Trace) (R : PubWeldsRest t)
    (h24 : ∀ r, t.pp r 8 = 1 → t.main r 527 = t.pub_ 38) (h25 : ∀ r, t.pp r 8 = 1 → t.main r 528 = t.pub_ 39)
    (h26 : ∀ r, t.pp r 8 = 1 → t.main r 529 = t.pub_ 40) (h27 : ∀ r, t.pp r 8 = 1 → t.main r 530 = t.pub_ 41)
    (hold : ∀ l, l < 12 → ∀ r, t.pp r 7 = 1 → t.main r (515 + l) = t.pub_ l)
    (hnew : ∀ l, l < 12 → ∀ r, t.pp r 8 = 1 → t.main r (478 + l) = t.pub_ (12 + l)) : PubWelds t where
  BatchMsg_ogc62 := R.BatchMsg_ogc62
  BatchMsg_ogc63 := R.BatchMsg_ogc63
  BatchMsg_ogc64 := R.BatchMsg_ogc64
  BatchMsg_ogc65 := R.BatchMsg_ogc65
  BatchMsg_ogc66 := R.BatchMsg_ogc66
  BatchMsg_ogc67 := R.BatchMsg_ogc67
  BatchMsg_ogc68 := R.BatchMsg_ogc68
  BatchMsg_ogc69 := R.BatchMsg_ogc69
  BatchMsg_ogc70 := R.BatchMsg_ogc70
  BatchMsg_ogc71 := R.BatchMsg_ogc71
  BatchMsg_ogc72 := R.BatchMsg_ogc72
  BatchMsg_ogc73 := R.BatchMsg_ogc73
  Sig_ogc36 := R.Sig_ogc36
  Sig_ogc37 := R.Sig_ogc37
  Sig_ogc38 := R.Sig_ogc38
  Sig_ogc39 := R.Sig_ogc39
  Sig_ogc40 := R.Sig_ogc40
  Sig_ogc41 := R.Sig_ogc41
  Sig_ogc42 := R.Sig_ogc42
  Sig_ogc43 := R.Sig_ogc43
  Sig_ogc44 := R.Sig_ogc44
  Sig_ogc45 := R.Sig_ogc45
  Sig_ogc46 := R.Sig_ogc46
  Sig_ogc47 := R.Sig_ogc47
  StateRail_ogc252 := (hold 0 (by norm_num))
  StateRail_ogc253 := (hold 1 (by norm_num))
  StateRail_ogc254 := (hold 2 (by norm_num))
  StateRail_ogc255 := (hold 3 (by norm_num))
  StateRail_ogc256 := (hold 4 (by norm_num))
  StateRail_ogc257 := (hold 5 (by norm_num))
  StateRail_ogc258 := (hold 6 (by norm_num))
  StateRail_ogc259 := (hold 7 (by norm_num))
  StateRail_ogc260 := (hold 8 (by norm_num))
  StateRail_ogc261 := (hold 9 (by norm_num))
  StateRail_ogc262 := (hold 10 (by norm_num))
  StateRail_ogc263 := (hold 11 (by norm_num))
  StateRail_ogc264 := (hnew 0 (by norm_num))
  StateRail_ogc265 := (hnew 1 (by norm_num))
  StateRail_ogc266 := (hnew 2 (by norm_num))
  StateRail_ogc267 := (hnew 3 (by norm_num))
  StateRail_ogc268 := (hnew 4 (by norm_num))
  StateRail_ogc269 := (hnew 5 (by norm_num))
  StateRail_ogc270 := (hnew 6 (by norm_num))
  StateRail_ogc271 := (hnew 7 (by norm_num))
  StateRail_ogc272 := (hnew 8 (by norm_num))
  StateRail_ogc273 := (hnew 9 (by norm_num))
  StateRail_ogc274 := (hnew 10 (by norm_num))
  StateRail_ogc275 := (hnew 11 (by norm_num))
  TxSums_ogc24 := h24
  TxSums_ogc25 := h25
  TxSums_ogc26 := h26
  TxSums_ogc27 := h27

end Specie.Machines.PubWeldSat
