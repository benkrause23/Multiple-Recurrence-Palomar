module

public import MultipleRecurrence.Paper.FromMove.CountBuild

/-! # The deterministic counting in the proof of Theorem 1.1 from Proposition 2.2

Source lines 158–186 of `sources/Multilinear_Jumps_Standalone.tex`.

* `card_retained_ge`: a pair `(u, v)` of lengths is retained at at least `3/4` of the sites of
  `[1, 2^K]` (source line 162).
* `pointwise_count`: the pointwise bound on the number of retained pairs obtained by applying the
  conclusion of Proposition 2.2 to the list of entries built from the retained pairs
  (source lines 165–180). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MultilinearJumps

variable {m : ℕ}

open Classical in
theorem card_retained_ge (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) {K R u v : ℕ}
    (hR : 16 * Paper.bStar b * R ≤ 2 ^ K) (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ R) :
    (3 / 4 : ℝ) * 2 ^ K ≤
      (((Finset.Icc 1 (2 ^ K : ℤ)).filter fun x ↦ Paper.Retained b x (u, v)).card : ℝ) :=
  FromMove.card_retained_ge_aux hm b hb0 hR hu huv hv

open Classical in
theorem pointwise_count (hm : 1 ≤ m) (b : Fin m → ℤ) (hb0 : ∀ i, b i ≠ 0) (C : ℝ)
    (hC : ∀ P : Finset ℤ, Paper.IsDyadicRoot P →
        ∀ v : Fin m → ℤ → ℝ, (∀ i, ∀ y ∈ P, |v i y| ≤ 1) →
        ∀ L : List Paper.Entry, (∀ a ∈ L, a.IsValid b (32 * (Paper.bStar b : ℝ)) P) →
        Paper.SiteCondition P L → Paper.HostsOrdered L →
        ∀ η : ℝ, 0 < η → η < 1 / 2 →
        ∃ fates : List Paper.Fate, fates.length = L.length ∧
          (∀ p ∈ L.zip fates, p.2.IsAllowed b (32 * (Paper.bStar b : ℝ)) P p.1) ∧
          Paper.totalCost b v L fates ≤ η * P.card ∧
          Paper.HostsOrdered (Paper.applyFates b L fates) ∧
          (∑ I ∈ Paper.occupiedHosts (Paper.applyFates b L fates), (I.card : ℝ)) ≤
            (2 + η⁻¹) ^ C * P.card)
    {K R k : ℕ} (hR : 16 * Paper.bStar b * R ≤ 2 ^ K) (hk : 1 ≤ k) {lam η : ℝ}
    (hlam : 0 < lam) (hlam2 : lam ≤ 2) (hη : 0 < η) (hη2 : η < 1 / 2)
    (v : Fin m → ℤ → ℝ) (hv : ∀ i, ∀ y ∈ Finset.Icc 1 (2 ^ K : ℤ), |v i y| ≤ 1)
    (S : Finset ℤ) (hS : S ⊆ Finset.Icc 1 (2 ^ K : ℤ)) (p : ℤ → Fin k → ℕ × ℕ)
    (hp : ∀ x ∈ S, ∀ j, 1 ≤ (p x j).1 ∧ (p x j).1 < (p x j).2 ∧ (p x j).2 ≤ R)
    (hchain : ∀ x ∈ S, ∀ j j' : Fin k, j < j' → (p x j).2 ≤ (p x j').1)
    (hjump : ∀ x ∈ S, ∀ j, Paper.Retained b x (p x j) →
      lam < |Paper.intAverage b v (p x j).2 x - Paper.intAverage b v (p x j).1 x|) :
    (((S ×ˢ (Finset.univ : Finset (Fin k))).filter
        fun xj ↦ Paper.Retained b xj.1 (p xj.1 xj.2)).card
        : ℝ) ≤
      8 * k * η * 2 ^ K / lam +
        (3 + 4 * lam⁻¹ * Real.log (32 * Paper.bStar b)) * (2 + η⁻¹) ^ C * 2 ^ K := by
  set w : ℝ := 1 / (2 * k) with hw
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hwpos : 0 < w := by positivity
  have hbs := FromMove.one_le_bStar hm b hb0
  set P : Finset ℤ := Finset.Icc 1 (2 ^ K : ℤ) with hP
  have hPcard : P.card = 2 ^ K := by
    have : ((2 : ℤ) ^ K + 1 - 1) = ((2 ^ K : ℕ) : ℤ) := by push_cast; ring
    rw [hP, Int.card_Icc, this, Int.toNat_natCast]
  have hPcardR : (P.card : ℝ) = 2 ^ K := by rw [hPcard]; push_cast; rfl
  have hroot : Paper.IsDyadicRoot P := ⟨1, K, by rw [hP, add_sub_cancel_left]⟩
  obtain ⟨Tl, hnd, hmem, hpw⟩ := FromMove.exists_enum (k := k) S
    (fun x j ↦ Paper.Retained b x (p x j))
  set T := (S ×ˢ (Finset.univ : Finset (Fin k))).filter
    (fun xj ↦ Paper.Retained b xj.1 (p xj.1 xj.2)) with hT
  have hTcard : T.card = Tl.length := by
    have : Tl.toFinset = T := by
      ext q
      simp only [List.mem_toFinset, hmem, hT, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true]
    rw [← this, List.toFinset_card_of_nodup hnd]
  set ba : ℤ × Fin k → ℤ × ℕ × ℕ := fun q ↦ (q.1, (p q.1 q.2).1, (p q.1 q.2).2) with hba
  set L := FromMove.baseList (Paper.bStar b) w ba Tl with hL
  have hTl : ∀ q ∈ Tl, q.1 ∈ S ∧ Paper.Retained b q.1 (p q.1 q.2) := fun q hq ↦ (hmem q).1 hq
  have hlen16 : ∀ q ∈ Tl, ∀ n, n ≤ (p q.1 q.2).2 → 16 * Paper.bStar b * n ≤ 2 ^ K := by
    intro q hq n hn
    have := (hp q.1 (hTl q hq).1 q.2).2.2
    exact le_trans (by gcongr; omega) hR
  -- validity
  have hvalid : ∀ a ∈ L, a.IsValid b (32 * (Paper.bStar b : ℝ)) P := by
    intro e he
    obtain ⟨q, hq, hq'⟩ := FromMove.mem_baseList he
    obtain ⟨hqS, hret⟩ := hTl q hq
    have hqP : q.1 ∈ P := hS hqS
    have hpq := hp q.1 hqS q.2
    rcases hq' with rfl | rfl
    · exact ⟨hqP, FromMove.isDyadicIn_assigned (hlen16 q hq _ hpq.2.1.le |>.trans' le_rfl) hqP,
        hret.1, hwpos⟩
    · exact ⟨hqP, FromMove.isDyadicIn_assigned (hlen16 q hq _ le_rfl) hqP, hret.2, hwpos⟩
  have hsite : Paper.SiteCondition P L := by
    intro x hx
    rw [hL, FromMove.site_sum]
    have hlenk : (Tl.filter fun a ↦ (ba a).1 = x).length ≤ k := by
      have hnd' : ((Tl.filter fun a ↦ (ba a).1 = x).map Prod.snd).Nodup := by
        apply List.Nodup.map_on _ (hnd.filter _)
        intro a ha a' ha' h
        simp only [List.mem_filter, decide_eq_true_eq, hba] at ha ha'
        exact Prod.ext (by rw [ha.2, ha'.2]) h
      have := hnd'.length_le_card
      simpa using this
    have hl : ((Tl.filter fun a ↦ (ba a).1 = x).length : ℝ) ≤ k := by exact_mod_cast hlenk
    calc 2 * w * ((Tl.filter fun a ↦ (ba a).1 = x).length : ℝ)
        = ((Tl.filter fun a ↦ (ba a).1 = x).length : ℝ) / k := by rw [hw]; field_simp
      _ ≤ 1 := by rw [div_le_one hk']; exact hl
  have hord0 : Paper.HostsOrdered L := by
    rw [FromMove.hostsOrdered_iff, hL]
    unfold FromMove.baseList
    rw [List.pairwise_flatMap]
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · rw [List.pairwise_pair]
      intro _
      exact FromMove.assigned_mono (le_of_lt (hp q.1 (hTl q hq).1 q.2).2.1) _
    · refine List.Pairwise.imp_of_mem ?_ hpw
      rintro ⟨x, j⟩ ⟨x', j'⟩ hq hq' hlt e he e' he' hcen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
      have hq1 : x = x' := by
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> exact hcen
      subst hq1
      have hqq := hchain x (hTl _ hq).1 j j' (hlt rfl)
      have h1 := (hp x (hTl _ hq).1 j).2.1
      have h2 := (hp x (hTl _ hq').1 j').2.1
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
        exact FromMove.assigned_mono (by simp only [hba] at *; omega) _
  obtain ⟨F, hFlen, hallow, hcostF, hordF, hpackF⟩ :=
    hC P hroot v (fun i y hy ↦ hv i y hy) L hvalid hsite hord0 η hη hη2
  have hFlen' : F.length = 2 * Tl.length := by rw [hFlen, hL, FromMove.baseList_length]
  obtain ⟨G, hG, rfl⟩ := FromMove.regroup Tl.length F hFlen'
  set Pl := List.zipWith (FromMove.mkItm ba) Tl G with hPl
  have hz := FromMove.zip_eq b w ba Tl G hG
  have hTc : Paper.totalCost b v L (FromMove.fatesList G) =
      (Pl.map (FromMove.Itm.cost b v w)).sum := by
    unfold Paper.totalCost; rw [hL, hz, FromMove.cost_flat]
  have hAF : Paper.applyFates b L (FromMove.fatesList G) = FromMove.finalList b w Pl := by
    unfold Paper.applyFates; rw [hL, hz, FromMove.applyFates_flat]
  have hproj : ∀ it ∈ Pl, ∃ q ∈ Tl, it.x = q.1 ∧ it.u = (p q.1 q.2).1 ∧
      it.v = (p q.1 q.2).2 := by
    intro it hit
    have h := List.mem_map_of_mem (f := fun it : FromMove.Itm ↦ (it.x, it.u, it.v)) hit
    rw [FromMove.zipWith_proj ba Tl G hG] at h
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h
    simp only [hba, Prod.mk.injEq] at hqe
    exact ⟨q, hq, hqe.1.symm, hqe.2.1.symm, hqe.2.2.symm⟩
  have key := FromMove.core_count hm b hb0 v hk hlam hlam2 hη Pl
    (by
      intro it hit
      obtain ⟨q, hq, hx, hu, hv'⟩ := hproj it hit
      rw [hx, hu, hv']; exact (hTl q hq).2)
    (by
      intro it hit
      obtain ⟨q, hq, hx, hu, hv'⟩ := hproj it hit
      have := hp q.1 (hTl q hq).1 q.2
      rw [hu, hv']; exact ⟨this.1, this.2.1⟩)
    (by
      have h1 : (Pl.map fun it : FromMove.Itm ↦ (it.x, it.u, it.v)).Pairwise
          fun t t' ↦ t.1 = t'.1 → t.2.2 ≤ t'.2.1 := by
        rw [hPl, FromMove.zipWith_proj ba Tl G hG, List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hpw
        rintro ⟨x, j⟩ ⟨x', j'⟩ hq hq' hlt hx
        have hx' : x = x' := hx
        subst hx'
        exact hchain x (hTl _ hq).1 j j' (hlt rfl)
      exact List.pairwise_map.1 h1)
    (by
      intro it hit
      obtain ⟨q, hq, hx, hu, hv'⟩ := hproj it hit
      rw [hx, hu, hv']; exact hjump q.1 (hTl q hq).1 q.2 (hTl q hq).2)
    (by
      intro it hit
      obtain ⟨q, hq, hx, hu, hv'⟩ := hproj it hit
      obtain ⟨hqS, hret⟩ := hTl q hq
      have hpq := hp q.1 hqS q.2
      rw [hx, hu, hv']
      apply FromMove.abs_intAverage_sub_le b v q.1 hpq.1 hpq.2.1
      intro n hn i
      exact hv i _ (FromMove.sampled_mem (hlen16 q hq _ le_rfl) (hS hqS) hret.2 hn i))
    (by
      intro it hit J hJ
      have hmem' : (it.entU b w, it.fu) ∈ L.zip (FromMove.fatesList G) := by
        rw [hL, hz, List.mem_flatMap]; exact ⟨it, hit, by simp⟩
      have h := hallow _ hmem'
      have h' : Paper.Fate.IsAllowed b (32 * (Paper.bStar b : ℝ)) P (it.entU b w) it.fu := h
      rw [hJ] at h'
      exact h'.2.2.2.1)
    (by
      intro it hit J hJ
      have hmem' : (it.entV b w, it.fv) ∈ L.zip (FromMove.fatesList G) := by
        rw [hL, hz, List.mem_flatMap]; exact ⟨it, hit, by simp⟩
      have h := hallow _ hmem'
      have h' : Paper.Fate.IsAllowed b (32 * (Paper.bStar b : ℝ)) P (it.entV b w) it.fv := h
      rw [hJ] at h'
      exact h'.2.2.2.1)
    (by rw [hTc, hPcardR] at hcostF; exact hcostF)
    (by rw [hAF] at hordF; exact (FromMove.hostsOrdered_iff _).1 hordF)
    (by rw [hAF, hPcardR] at hpackF; exact hpackF)
  rw [hTcard, ← FromMove.zipWith_length ba Tl G hG]
  exact key

end MultilinearJumps

end
