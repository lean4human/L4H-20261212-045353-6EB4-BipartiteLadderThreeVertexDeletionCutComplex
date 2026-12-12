import Mathlib

open scoped BigOperators ContinuousMap

abbrev LadderCutVertex (n : ℕ) := Fin n × Bool

def ladderCutNext {n : ℕ} [NeZero n] (i : Fin n) : Fin n :=
  i + 1

private theorem ladderCutNext_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    ladderCutNext i ≠ i := by
  intro h
  have hlarge : 1 < n := by omega
  have hval : (ladderCutNext i).val = (i.val + 1) % n := by
    simp [ladderCutNext, Fin.val_add, Nat.mod_eq_of_lt hlarge]
  rw [h] at hval
  have hi := i.isLt
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hwrap : i.val + 1 = n := by omega
    rw [hwrap, Nat.mod_self] at hval
    omega

def ladderCutRailRow {n : ℕ} (twisted : Bool) (i : Fin n) (row : Bool) : Bool :=
  if i.val + 1 = n ∧ twisted = true then !row else row

def ladderCutGraph (n : ℕ) [NeZero n] (twisted : Bool) (hn : 2 ≤ n) :
    SimpleGraph (LadderCutVertex n) where
  Adj u v :=
    (v.1 = u.1 ∧ v.2 = !u.2) ∨
    (v.1 = ladderCutNext u.1 ∧ v.2 = ladderCutRailRow twisted u.1 u.2) ∨
    (u.1 = ladderCutNext v.1 ∧ u.2 = ladderCutRailRow twisted v.1 v.2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hcol, hrow⟩ | h | h
    · exact Or.inl ⟨hcol.symm, by simp [hrow]⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, hrow⟩ | ⟨hcol, _⟩ | ⟨hcol, _⟩
    · cases u.2 <;> simp at hrow
    · exact ladderCutNext_ne hn u.1 hcol.symm
    · exact ladderCutNext_ne hn u.1 hcol.symm⟩

def ladderTripleCut (n : ℕ) (hn : 5 ≤ n) (twisted : Bool) :
    PreAbstractSimplicialComplex (LadderCutVertex n) :=
  letI : NeZero n := ⟨by omega⟩
  let G := ladderCutGraph n twisted (by omega)
  { faces := {s | s.Nonempty ∧ ∃ d : Finset (LadderCutVertex n),
        d.card = 3 ∧ ¬ (G.induce {v | v ∉ d}).Connected ∧ s ⊆ d}
    isRelLowerSet_faces := by
      rintro s ⟨hs, d, hd, hdis, hsub⟩
      exact ⟨hs, fun _ hts ht => ⟨ht, d, hd, hdis, hts.trans hsub⟩⟩ }

def ladderCutCoordinates {n : ℕ} (K : PreAbstractSimplicialComplex (LadderCutVertex n)) :
    Set (LadderCutVertex n → ℝ) :=
  {x | ∃ s : Finset (LadderCutVertex n), s ∈ K ∧
    (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧ ∀ v, v ∉ s → x v = 0}

abbrev LadderCutRealization {n : ℕ} (K : PreAbstractSimplicialComplex (LadderCutVertex n)) :=
  ↥(ladderCutCoordinates K)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n) (twisted : Bool),
    (if twisted then n % 2 = 1 else n % 2 = 0) →
    Nonempty (LadderCutRealization (ladderTripleCut n hn twisted) ≃ₕ (Circle ⊕ Circle))
