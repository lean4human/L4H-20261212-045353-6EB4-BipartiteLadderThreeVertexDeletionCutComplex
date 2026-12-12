-- trureturing-ref: 8a4451dc21897fc9d610982e80718ee527ef0609
import Target
import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderCircles

open D5.S3.Geometry.FiniteConeCollapse (realization realization_mem_iff)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn twisted hparity
  let K := BipartiteLadder.sourceCut n hn twisted
  have hcut : ladderTripleCut n hn twisted = K := rfl
  rw [hcut]
  have hcoordinates (x : LadderCutVertex n → ℝ) :
      x ∈ realization K ↔ x ∈ ladderCutCoordinates K := by
    constructor
    · intro hx
      obtain ⟨s, hs, h⟩ := (realization_mem_iff _ _).mp hx
      exact ⟨s, hs, h.1, h.2.1, h.2.2⟩
    · rintro ⟨s, hs, hnonneg, hsum, hzero⟩
      exact (realization_mem_iff _ _).mpr ⟨s, hs, hnonneg, hsum, hzero⟩
  let coordinates : Space K ≃ₜ LadderCutRealization K :=
    (Homeomorph.refl (LadderCutVertex n → ℝ)).subtype hcoordinates
  obtain ⟨h⟩ := BipartiteLadder.result n hn twisted hparity
  exact ⟨coordinates.symm.toHomotopyEquiv.trans h⟩
