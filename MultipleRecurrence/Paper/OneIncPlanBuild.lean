module

public import Mathlib.Algebra.BigOperators.Fin
public import MultipleRecurrence.Paper.OneIncPlanBuildDeleted
public import MultipleRecurrence.Paper.OneIncPlanBuildDense

/-! # Lemma 4.1, Steps 4-5: the plan (C12)

`plan_exists`: the plan with destinations (the smallest boundary-chain interval whose middle half
contains the host, truncated to the first dense host at the center), discards of the boundary
chains and of small collections. The helper definitions are in `OneIncPlanBuild*` files, namespace
`MultilinearJumps.OneIncPlanBuild`. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

variable {C₀ a₀ pstar qq K R : ℝ} {P : Finset ℤ} {v : Fin m → ℤ → ℝ} {L : List Paper.Entry}
  {b : Fin m → ℤ}

/-- (C12) the plan: destinations (proposal `J`, truncated to the first dense host `K` at the
center), discards of boundary chains and of small collections.  Inputs: the three numerical
consequences of (gap), `R₀ = ⌈(T_*+1)/a₀⌉`. -/
theorem plan_exists (S3 : Stage3 b C₀ a₀ pstar qq K R P v L) (hP : Paper.IsDyadicRoot P)
    (hm : 1 ≤ m) (hb0 : ∀ i, b i ≠ 0) (h8 : 8 * (Paper.bStar b : ℝ) ≤ C₀)
    (hL : ∀ a ∈ L, a.IsValid b C₀ P) (hsite : Paper.SiteCondition P L)
    (hord : Paper.HostsOrdered L)
    (p p' Q₀ : ℝ) (hp' : p' ≤ p) (ha₀ : 0 < a₀)
    (hdens : ∀ I ∈ Paper.occupiedHosts L, Real.exp (-p) ≤ density L I)
    (hHs : ∀ I, I ∈ S3.Hs ↔ I ∈ Paper.occupiedHosts L ∧ density L I < Real.exp (-p') ∧
      Real.exp Q₀ ≤ I.card)
    (h1 : Real.exp (-p') * (1 + Q₀ / Real.log 2) ≤ a₀)
    (h5 : 8 * Real.exp (-p') * (⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ : ℝ) * R *
      ((oiTstar m C₀ a₀ : ℝ) + 1) ≤ a₀)
    (h6 : Real.exp (p' - p) * ((oiTstar m C₀ a₀ : ℝ) + 1) ≤ a₀)
    (hR₀ : ((oiTstar m C₀ a₀ : ℝ) + 1) / ⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊ ≤ a₀) :
    Nonempty (Plan S3 p p') := by
  have _ := hdens
  have hHs' : ∀ I ∈ S3.Hs, density L I < Real.exp (-p') := fun I hI => ((hHs I).1 hI).2.1
  exact ⟨{
    fate := OneIncPlanBuild.planFate S3 p p' ⌈((oiTstar m C₀ a₀ : ℝ) + 1) / a₀⌉₊
    allowed := fun a => OneIncPlanBuild.planFate_allowed S3 hP hm hb0 h8 hL p p' _ a
    ordered := OneIncPlanBuild.planFate_ordered S3 hP hL hord p p' _
    dense := OneIncPlanBuild.planFate_dense S3 hL p p' hHs' _
    deleted_weight := OneIncPlanBuild.deleted_weight_le S3 hP hm hb0 h8 hL hsite p p' Q₀ hp' ha₀
      hHs h1 h5 h6 hR₀
    moved_between := fun a J h => OneIncPlanBuild.planFate_moved_between S3 hL p p' _ a J h
    moved_collection := fun a J h =>
      OneIncPlanBuild.planFate_collection S3 hL p p' hp' hHs' _ a J h
    dense_kept := fun a h => OneIncPlanBuild.planFate_dense_kept S3 p p' _ a h }⟩

end MultilinearJumps

end

