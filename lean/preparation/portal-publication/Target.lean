import Mathlib

/-- The least natural number missing from a finite set of natural numbers. -/
def PNimArithmeticProgression.mex (s : Finset Nat) : Nat :=
  (Finset.range (s.card + 1) \ s).min' (by
    apply Finset.sdiff_nonempty.mpr
    intro h
    have hc := Finset.card_le_card h
    simp only [Finset.card_range] at hc
    omega)

/-- A partition is represented by its nonincreasing positive row lengths. -/
abbrev PNimArithmeticProgression.Position := List Nat

/-- Delete the indicated zero-based diagram columns and merge what remains. -/
def PNimArithmeticProgression.deleteColumns (p deleted : PNimArithmeticProgression.Position) :
    PNimArithmeticProgression.Position :=
  (p.map fun n => n - (deleted.filter fun j => j < n).length).filter (· != 0)

/-- Delete a nonempty subset of rows. -/
def PNimArithmeticProgression.rowMoves (p : PNimArithmeticProgression.Position) : List PNimArithmeticProgression.Position :=
  p.sublists.filter (fun q => q.length < p.length)

/-- Delete a nonempty subset of the columns present in the first row. -/
def PNimArithmeticProgression.columnMoves (p : PNimArithmeticProgression.Position) :
    List PNimArithmeticProgression.Position :=
  ((List.range (p.headD 0)).sublists.filter (· != [])).map (PNimArithmeticProgression.deleteColumns p)

/-- All 1-PNim followers. The sum filter is redundant on positive partitions. -/
def PNimArithmeticProgression.moves (p : PNimArithmeticProgression.Position) : List PNimArithmeticProgression.Position :=
  (PNimArithmeticProgression.rowMoves p ++ PNimArithmeticProgression.columnMoves p).filter (fun q => q.sum < p.sum)

/-- The 1-PNim Grundy function, recursively evaluated by cell count. -/
def PNimArithmeticProgression.grundy : PNimArithmeticProgression.Position → Nat :=
  (measure List.sum).wf.fix fun p rec =>
    PNimArithmeticProgression.mex ((PNimArithmeticProgression.moves p).attach.map (fun q => rec q.val (by
      have hq := q.property
      simp only [PNimArithmeticProgression.moves, List.mem_filter] at hq
      have hdecreases : q.val.sum < p.sum := of_decide_eq_true hq.2
      exact hdecreases))).toFinset

/-- Conjecture three for all positive parameters of the progression. -/
def wishpool_target_prop : Prop :=
  ∀ i s k : Nat, 0 < i → 0 < s → 0 < k →
    let partition := (List.range k).reverse.map (fun j => i + j * s)
    PNimArithmeticProgression.grundy partition = i + (k - 1) * s + k - 1
