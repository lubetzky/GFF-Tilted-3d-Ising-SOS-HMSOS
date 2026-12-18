-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalComponentTailStatement
public import TiltedIsing.Impl.Sos.InteractingWitnessTailStatement
import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicComponentDecoration
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmAveraging
import TiltedIsing.Impl.Sos.ConditionalLocalityCollectionBudget
import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessBudget
import TiltedIsing.Impl.Sos.SosMarkedInputFixedFatContainment
import TiltedIsing.Impl.Sos.OverlapGasDeletion

/-! # The SOS component tail from the interacting witness tail -/

public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Interface TiltedIsing.Impl.RG Filter Topology
open scoped Classical BigOperators ENNReal

noncomputable section

private theorem gas_event_weight_le {G : Overlap.GasTypeCarrier} {z : G.Carrier → NNReal}
    (Q : G.Carrier → Prop) :
    (∑' F : Overlap.TypeGas.GasAllowedFamily (G := G) Set.univ,
      if ∃ d ∈ F.1.1, Q d then Overlap.TypeGas.familyWeight G z F.1 else 0) ≤
      (∑' d : G.Carrier, if Q d then (z d : ENNReal) else 0) *
        Overlap.TypeGas.partition z Set.univ := by
  let E := Overlap.TypeGas.GasAllowedFamily (G := G) Set.univ
  let w (F : E) := Overlap.TypeGas.familyWeight G z F.1
  let f (F : E) (d : G.Carrier) := if d ∈ F.1.1 ∧ Q d then w F else 0
  calc
    _ ≤ ∑' F : E, ∑' d, f F d := by
      apply ENNReal.tsum_le_tsum
      intro F
      split
      · rename_i h
        obtain ⟨d, hd, hQ⟩ := h
        have hdQ : d ∈ F.1.1 ∧ Q d := ⟨hd, hQ⟩
        simpa only [f, if_pos hdQ, w] using (ENNReal.le_tsum (f := f F) d)
      · exact zero_le
    _ = ∑' d, ∑' F : E, f F d := ENNReal.tsum_comm
    _ ≤ ∑' d, (if Q d then (z d : ENNReal) else 0) *
        Overlap.TypeGas.partition z Set.univ := by
      apply ENNReal.tsum_le_tsum
      intro d
      by_cases hQ : Q d
      · let J : Finset G.Carrier := {d}
        have h := ENNReal.tsum_comp_le_tsum_of_injective
          (Overlap.TypeGas.deleteCollection_injective (G := G) (L := Set.univ) J) w
        have he : (∑' F : E, f F d) =
            ∑' F : Overlap.TypeGas.CollectionOccurrence (G := G) (L := Set.univ) J, w F.1 := by
          let S : Set E := {F | J ⊆ F.1.1}
          change _ = ∑' F : S, w F.1
          rw [tsum_subtype S w]
          apply tsum_congr
          intro F
          simp [f, S, J, hQ, Set.indicator]
        rw [he, if_pos hQ]
        simp only [w, Overlap.TypeGas.deleteCollection_weight J, J, Finset.prod_singleton,
          ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl h
      · simp [f, hQ]
    _ = _ := ENNReal.tsum_mul_right

private theorem history_event_weight_le {H : Type} {G : Overlap.GasTypeCarrier}
    (z : G.Carrier → NNReal)
    (e : H ≃ Overlap.TypeGas.GasAllowedFamily (G := G) Set.univ)
    (w : H → ENNReal) (hw : ∀ h, w h = Overlap.TypeGas.familyWeight G z (e h).1)
    (Q : G.Carrier → Prop) :
    (∑' h, if ∃ d ∈ (e h).1.1, Q d then w h else 0) ≤
      (∑' d, if Q d then (z d : ENNReal) else 0) * Overlap.TypeGas.partition z Set.univ := by
  rw [← e.symm.tsum_eq]
  refine (le_of_eq ?_).trans (gas_event_weight_le (G := G) (z := z) Q)
  apply tsum_congr
  intro F
  simp only [hw, e.apply_symm_apply]

variable {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (x : QuotientHexVertex (diagonalLattice n a b)) (s : ℕ)

private abbrev RootedComponentSupport (m : ℕ) :=
  {P : Finset (PeriodicTile n a b) //
    (P : Set _) ⊆ projectPeriodicTile n a b '' surfacePlaquetteImage φ.1 ∧
    ((honeycombTorus n a b).induce (periodicPatternSupport n a b P : Set _)).Connected ∧
    x ∈ periodicPatternSupport n a b P ∧ P.card = m}

private theorem rootedSupport_count (hφ : IsMonotoneSurface φ.1) (m C₀ : ℕ)
    (hcount : (TorusPatterns.rootedLozengePatterns x m).ncard ≤ C₀ ^ m) :
    Nat.card (RootedComponentSupport φ x m) ≤ C₀ ^ m := by
  let F := physicalFootprintReference φ hφ
  have hp := (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2
  let f (P : RootedComponentSupport φ x m) : TorusPatterns.rootedLozengePatterns x m :=
    ⟨periodicTilePattern n a b P.1,
      (periodicTilePattern_card n a b _ hp F.matching F.matching_agreement P.1 P.2.1).trans P.2.2.2.2,
      periodicTilePattern_matching n a b _ hp F.matching F.matching_agreement P.1 P.2.1,
      by rw [periodicTilePattern_support]; exact P.2.2.1,
      by rw [periodicTilePattern_support]; exact P.2.2.2.1⟩
  have hblack (P : RootedComponentSupport φ x m) :
      ∀ t ∈ P.1, t.1.2 = true := by
    intro t ht
    obtain ⟨p, hp', rfl⟩ := P.2.1 ht
    exact projectPeriodicTile_black n a b p (hp.1 p hp')
  have hf : Function.Injective f := fun P Q he =>
    Subtype.ext (periodicTilePattern_injective_black (hblack P) (hblack Q) (congrArg Subtype.val he))
  letI : Finite (QuotientHexVertex (diagonalLattice n a b)) := inferInstance
  exact (Nat.card_le_card_of_injective f hf).trans hcount

private def rootedThin (d : SosOverlapComponent B φ hφ) : Prop :=
  (x ∈ periodicPatternSupport n a b d.1 ∧ s ≤ d.1.card) ∧
    sosEnlargedSummandIsThin β d.2.1 d.1

private theorem thin_root_activity (c : ℝ) (C₀ : ℕ)
    (henv : ∀ P : Finset (PeriodicTile n a b),
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P ≤
        ENNReal.ofReal (Real.exp (-c * β ^ (2/5 : ℝ) * P.card)))
    (hcount : ∀ m, (TorusPatterns.rootedLozengePatterns x m).ncard ≤ C₀ ^ m)
    (hlarge : Real.log (2 * (C₀ : ℝ)) ≤ c / 2 * β ^ (2/5 : ℝ))
    (hC₀ : 0 < C₀) (hA : 0 ≤ c / 2 * β ^ (2/5 : ℝ)) :
    (∑' d : SosOverlapComponent B φ hφ,
      if rootedThin B φ hφ x s d then
        (sosOverlapGasActivity B φ hφ d : ENNReal) else 0) ≤
      ENNReal.ofReal (2 * Real.exp (-(c / 2) * β ^ (2/5 : ℝ) * s)) := by
  let A := c / 2 * β ^ (2/5 : ℝ)
  let q : ENNReal := (2 : ENNReal)⁻¹
  let K := ENNReal.ofReal (Real.exp (-A * s))
  let w (m : ℕ) (P : RootedComponentSupport φ x m) :=
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P.1
  have hgroup :
      (∑' d : SosOverlapComponent B φ hφ,
        if rootedThin B φ hφ x s d then
          (sosOverlapGasActivity B φ hφ d : ENNReal) else 0) ≤
      ∑' m : ℕ, if s ≤ m then ∑' P : RootedComponentSupport φ x m, w m P else 0 := by
    let S : Set (SosOverlapComponent B φ hφ) := {d | x ∈ periodicPatternSupport n a b d.1 ∧ s ≤ d.1.card}
    let D := ↥S
    let f (d : D) :
        Σ m : ℕ, Σ P : RootedComponentSupport φ x m, SosOverlapComponentAt B φ hφ P.1 :=
      ⟨d.1.1.card, ⟨d.1.1, sosOverlapComponent_in_reference B φ hφ d.1,
        sosEnlargedSummand_pattern_connected B d.1.2.1 d.1.1 d.1.2.2, d.2.1, rfl⟩, d.1.2⟩
    let g (p : Σ m : ℕ, Σ P : RootedComponentSupport φ x m, SosOverlapComponentAt B φ hφ P.1) :=
      if s ≤ p.1 then
        if sosEnlargedSummandIsThin β p.2.2.1 p.2.1.1 then
          ENNReal.ofReal (Real.exp (-β * p.2.2.1.excess)) else 0 else 0
    have hf : Function.Injective f := by
      intro d e he
      exact Subtype.ext (congrArg (fun p => (⟨p.2.1.1, p.2.2⟩ : SosOverlapComponent B φ hφ)) he)
    calc
      _ = ∑' d : D, g (f d) := by
        let weight (d : SosOverlapComponent B φ hφ) : ENNReal :=
          if s ≤ d.1.card then
            if sosEnlargedSummandIsThin β d.2.1 d.1 then ENNReal.ofReal (Real.exp (-β * d.2.1.excess)) else 0
          else 0
        change _ = ∑' d : S, weight d.1
        rw [tsum_subtype S weight]
        apply tsum_congr
        intro d
        have hmem : d ∈ S ↔ x ∈ periodicPatternSupport n a b d.1 ∧ s ≤ d.1.card := Iff.rfl
        rw [Set.indicator_apply]
        unfold rootedThin
        by_cases hd : x ∈ periodicPatternSupport n a b d.1 ∧ s ≤ d.1.card
        · rw [if_pos (hmem.mpr hd)]
          simp only [weight, hd, hd.2, true_and, if_true, sosOverlapGasActivity,
            ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.exp_nonneg _)]
          rfl
        · rw [if_neg (fun h => hd (hmem.mp h)), if_neg (fun h => hd h.1)]
      _ ≤ ∑' p, g p := ENNReal.tsum_comp_le_tsum_of_injective hf g
      _ = _ := by
        rw [ENNReal.tsum_sigma' g]
        apply tsum_congr
        intro m
        by_cases hm : s ≤ m
        · simp only [g, hm, if_true]
          rw [ENNReal.tsum_sigma' (fun p : Σ P : RootedComponentSupport φ x m,
              SosOverlapComponentAt B φ hφ P.1 =>
            if sosEnlargedSummandIsThin β p.2.1 p.1.1 then
              ENNReal.ofReal (Real.exp (-β * p.2.1.excess)) else 0)]
          exact tsum_congr fun P => sosContributingHistory_thin_sum B φ hφ P.1
        · simp [g, hm]
  refine hgroup.trans ?_
  calc
    _ ≤ ∑' m : ℕ, K * q ^ m := by
      apply ENNReal.tsum_le_tsum
      intro m
      by_cases hm : s ≤ m
      · have hsm : (s : ℝ) ≤ m := by exact_mod_cast hm
        letI : Finite (PeriodicTile n a b) := inferInstance
        letI : Fintype (RootedComponentSupport φ x m) := Fintype.ofFinite _
        have hcard : Fintype.card (RootedComponentSupport φ x m) ≤ C₀ ^ m := by
          rw [← Nat.card_eq_fintype_card]
          exact rootedSupport_count φ x hφ m C₀ (hcount m)
        have hreal : ((C₀ : ℝ) ^ m) * Real.exp (-c * β ^ (2/5 : ℝ) * m) ≤
            Real.exp (-A * s) * (1/2 : ℝ) ^ m := by
          have hbase : (C₀ : ℝ) * Real.exp (-A) ≤ 1/2 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            have he := Real.exp_le_exp.mpr hlarge
            rw [Real.exp_log (by positivity)] at he
            linarith
          rw [show -c * β ^ (2/5 : ℝ) * (m : ℝ) = -A * m + (m : ℝ) * (-A) by dsimp [A]; ring,
            Real.exp_add, Real.exp_nat_mul]
          rw [mul_left_comm, ← mul_pow]
          exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsm (neg_nonpos.mpr hA)))
            (pow_le_pow_left₀ (by positivity) hbase _) (by positivity) (by positivity)
        rw [if_pos hm, tsum_fintype]
        calc
          _ ≤ ∑ _P : RootedComponentSupport φ x m,
              ENNReal.ofReal (Real.exp (-c * β ^ (2/5 : ℝ) * m)) :=
            Finset.sum_le_sum fun P _ => by simpa only [w, P.2.2.2.2] using henv P.1
          _ ≤ ((C₀ ^ m : ℕ) : ENNReal) *
              ENNReal.ofReal (Real.exp (-c * β ^ (2/5 : ℝ) * m)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            gcongr
          _ ≤ K * q ^ m := by
            have hq : q = ENNReal.ofReal (1/2 : ℝ) := by norm_num [q, ENNReal.ofReal_div_of_pos]
            rw [hq, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2),
              ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by simpa using hreal)
      · simp [hm]
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      rw [mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 3
      dsimp only [A]
      ring

set_option backward.isDefEq.respectTransparency false in
private theorem component_weight_le
    (T : ENNReal)
    (ht : (∑' d : SosOverlapComponent B φ hφ,
      if rootedThin B φ hφ x s d then
        (sosOverlapGasActivity B φ hφ d : ENNReal) else 0) ≤ T)
    (hf : ∀ P : Finset (PeriodicTile n a b),
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P ≠ 0 →
      periodicTilePattern n a b P ∈ sosMarkedInput_sixClassFamily_node β n a b) :
    (∑' h : twoStepHistory n a b φ hφ,
      if sosPhysicalComponentTailEvent B h x s then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0) ≤
      (T + (if sosReferenceWitnessEvent β n a b x s (sosPhysicalReferenceEdgeSet φ) then 1 else 0)) *
        (∑' h : twoStepHistory n a b φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) := by
  let Q := rootedThin B φ hφ x s
  let E := sosReferenceWitnessEvent β n a b x s (sosPhysicalReferenceEdgeSet φ)
  let w (h : twoStepHistory n a b φ hφ) := ENNReal.ofReal (Real.exp (-β * h.excess))
  let e := sosHistory_overlapFullEquiv B φ hφ
  let ev (h : twoStepHistory n a b φ hφ) := ∃ d ∈ (e h).1.1, Q d
  have hsplit (h : twoStepHistory n a b φ hφ) :
      sosPhysicalComponentTailEvent B h x s → ev h ∨ E := by
    rintro ⟨A, hx, hs⟩
    let d := sosPeriodicComponentDecoration B h A
    by_cases hd : sosEnlargedSummandIsThin β d.2.1 d.1
    · exact Or.inl ⟨d, (sosHistory_overlapGasEquiv_mem_periodicComponent B h d).mpr ⟨A,rfl⟩,
        ⟨hx,hs⟩,hd⟩
    · right
      have hcoeff : sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B d.1 ≠ 0 := by
        rw [← sosContributingHistory_fat_sum]
        have hh := ENNReal.le_tsum (f :=
          fun k : SosPeriodicContributingHistory B φ hφ d.1 =>
            if ¬ sosEnlargedSummandIsThin β k.1 d.1 then w k.1 else 0) d.2
        rw [if_pos hd] at hh
        exact ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hh)
      let F := physicalFootprintReference φ hφ
      have hsub := sosOverlapComponent_in_reference B φ hφ d
      have hcard := periodicTilePattern_card n a b _
        (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2
        F.matching F.matching_agreement d.1 hsub
      have hx' : x ∈ TorusPatterns.lozengePatternSupport (periodicTilePattern n a b d.1) := by
        rw [periodicTilePattern_support]
        exact hx
      exact ⟨_, hf d.1 hcoeff,
        by simpa only [TorusPatterns.lozengePatternSupport, Finset.mem_biUnion, Sym2.mem_toFinset]
          using hx',
        hcard ▸ hs, sosReferencePattern_subset_edges φ hφ d.1 hsub⟩
  have hthin : (∑' h, if ev h then w h else 0) ≤ T * ∑' h, w h := by
    have hb := history_event_weight_le (G := sosOverlapGasCarrier B φ hφ)
      (sosOverlapGasActivity B φ hφ) e w (sosHistory_overlapGasEquiv_weight B φ hφ) Q
    exact hb.trans (mul_le_mul' ht (sosOverlapGas_partition_eq B φ hφ).le)
  calc
    _ ≤ ∑' h, ((if ev h then w h else 0) + (if E then 1 else 0) * w h) := by
      apply ENNReal.tsum_le_tsum
      intro h
      split
      · rename_i he
        rcases hsplit h he with hthin | hfat
        · simp [hthin, w]
        · simp [hfat, w]
      · exact zero_le
    _ ≤ _ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, add_mul]
      exact add_le_add_left hthin _

/-- The source component estimate,
conditional on the exact reference witness estimate. -/
theorem sosComponentTail_of_interactingWitnessTail
    (hwitness : SosInteractingWitnessTailStatement) : SosComponentTailStatement := by
  intro K hK
  obtain ⟨Cw, cw, βw, hCw, hcw, hw⟩ := hwitness K hK
  obtain ⟨ct, C₀, βt, hct, hC₀, henv, hcount⟩ := sosMixedEnvelopes_thinEnvelope_node
  obtain ⟨βp, hp⟩ := sosPhysicalComponentTailPartition_summable_pos
  let c := min (ct / 2) cw
  let C := max 2 Cw
  have hc : 0 < c := lt_min (by positivity) hcw
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hlarge : ∀ᶠ β : ℝ in atTop,
      Real.log (2 * (C₀ : ℝ)) ≤ ct / 2 * β ^ (2/5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop
      (by positivity : 0 < ct / 2)).eventually_ge_atTop _
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [eventually_ge_atTop βw, eventually_ge_atTop βt, eventually_ge_atTop βp,
    eventually_ge_atTop (1 : ℝ), hlarge, sosMarkedInput_fixedFatContainment]
    with β hβw hβt hβp hβ hlarge hfat
  obtain ⟨N, hN⟩ := hw β hβw
  refine ⟨N, ?_⟩
  intro n a b hn hs B x s hs'
  let t := 2 * Real.exp (-(ct / 2) * β ^ (2/5 : ℝ) * s)
  let W (M : RootingVolumeTorusTiling n a b) := sosReferenceWitnessEvent β n a b x s M.1.subgraph.edgeSet
  let Z (M : RootingVolumeTorusTiling n a b) := physicalSosMatchingPartition β M
  let w (d : SosPhysicalDiagonalHistory n a b) := Real.exp (-β * d.2.excess)
  let U (d : SosPhysicalDiagonalHistory n a b) := sosPhysicalComponentTailEvent B d.2 x s
  obtain ⟨hSum, hz⟩ := hp β hβp n a b
  have hloc (M : RootingVolumeTorusTiling n a b) :=
    component_weight_le B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) x s
      (ENNReal.ofReal t)
      (thin_root_activity B _ _ x s ct C₀ (henv β hβt n a b _ _ B)
        (fun m => hcount _ m x) hlarge hC₀
        (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)))
      (hfat n a b _ _ B)
  have hfinite (M : RootingVolumeTorusTiling n a b) :
      (∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M), ENNReal.ofReal (w ⟨M,h⟩)) ≠ ⊤ := by
    have hglobal : (∑' d, ENNReal.ofReal (w d)) ≠ ⊤ :=
      (ENNReal.ofReal_tsum_of_nonneg (fun d => Real.exp_nonneg _) hSum).symm ▸ ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hglobal (ENNReal.tsum_comp_le_tsum_of_injective
      (fun _ _ he => (Sigma.mk.inj_iff.mp he).2.eq) (fun d => ENNReal.ofReal (w d)))
  have hfiber (M : RootingVolumeTorusTiling n a b) :
      (∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M), if U ⟨M,h⟩ then w ⟨M,h⟩ else 0) ≤
        t * Z M + (if W M then Z M else 0) := by
    have he := hloc M
    rw [sosPhysicalImageReference_edges] at he
    have htop : (ENNReal.ofReal t + (if W M then 1 else 0)) *
        (∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
          (sosPhysicalImageReference_monotone M), ENNReal.ofReal (w ⟨M,h⟩)) ≠ ⊤ := by
      apply ENNReal.mul_ne_top _ (hfinite M)
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.ofReal_ne_top, by split <;> simp⟩
    have hb := ENNReal.toReal_mono htop he
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top (by split <;> simp),
      ENNReal.toReal_ofReal (show 0 ≤ t by positivity), sosCompleteHistoryPartition_toReal, add_mul,
      ENNReal.tsum_toReal_eq (by intro h; split <;> simp)] at hb
    simpa only [Z, W, U, w, apply_ite ENNReal.toReal, ENNReal.toReal_zero,
      ENNReal.toReal_one, apply_ite (· * physicalSosMatchingPartition β M), one_mul, zero_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hb
  letI : Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _
  let wU (d : SosPhysicalDiagonalHistory n a b) := if U d then w d else 0
  have hwU (d : SosPhysicalDiagonalHistory n a b) : 0 ≤ wU d ∧ wU d ≤ w d := by
    by_cases hd : U d
    · simp only [wU, hd, if_true, le_refl, and_true]
      exact Real.exp_nonneg _
    · simp only [wU, hd, if_false, le_refl, true_and]
      exact Real.exp_nonneg _
  have hUSum : Summable wU :=
    Summable.of_nonneg_of_le (fun d => (hwU d).1) (fun d => (hwU d).2) hSum
  have hfSummable (M : RootingVolumeTorusTiling n a b) :=
    (summable_sigma_of_nonneg (fun d : SosPhysicalDiagonalHistory n a b =>
      show 0 ≤ w d from Real.exp_nonneg _)).mp hSum |>.1 M
  have hZ : (∑' d, w d) = ∑' M, Z M := by
    rw [hSum.tsum_sigma' hfSummable]
    apply tsum_congr
    intro M
    change _ = physicalSosMatchingPartition β M
    rw [← sosCompleteHistoryPartition_toReal, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr fun _ => (ENNReal.toReal_ofReal (Real.exp_nonneg _)).symm
  have hjoint : sosPhysicalComponentTailProbability B x s ≤ t +
      sosInteractingWitnessProbability β n a b x s := by
    change (∑' d, wU d) / (∑' d, w d) ≤ _
    have hUSigma := (summable_sigma_of_nonneg (fun d => (hwU d).1)).mp hUSum
    rw [hUSum.tsum_sigma' hUSigma.1, hZ, sosInteractingWitnessProbability]
    have hpos : 0 < ∑' M, Z M := hZ ▸ hz
    apply (div_le_iff₀ hpos).mpr
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', ← tsum_mul_left]
    simp only [tsum_fintype, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun M _ => hfiber M
  apply hjoint.trans (add_le_add ?_ ((hN n a b hn hs x s hs').trans ?_))
  · apply mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) (by positivity)
    have hh := mul_le_mul_of_nonneg_right (min_le_left (ct / 2) cw)
      (Real.rpow_nonneg (show 0 ≤ β by linarith) (2/5))
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg hh) (Nat.cast_nonneg s)
  · apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) (by positivity)
    have hb : Real.sqrt β ≤ historyBudget β := by unfold historyBudget; exact Nat.le_ceil _
    have hm := max_le_max (le_refl (s : ℝ)) hb
    rw [max_comm (Real.sqrt β)]
    simpa only [neg_mul] using neg_le_neg (mul_le_mul (show c ≤ cw from min_le_right _ _) hm
      (le_trans (Real.sqrt_nonneg β) (le_max_right _ _)) hcw.le)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement for eq. (6.14) [`eq:history-group-tail`]

```lean
theorem sosComponentTail_of_interactingWitnessTail
 (hwitness: SosInteractingWitnessTailStatement): SosComponentTailStatement
```

*. The only premise is the exact RG witness-tail
 statement. Each application fixes `K` before either exponential constant
 or inverse-temperature threshold.
*. The conclusion is the tail of a complete periodic history
 at every root and every positive integer size, beyond the volume threshold
 selected at β. The source's `B` is the rounded `historyBudget β` in the
 witness statement. Its bound implies the existing component-tail display
 with `Real.sqrt β`.
*. Singleton deletion bounds the contribution of each
 complete thin component by its activity. The sum over decorations is the
 thin envelope. The size sum uses the rooted-pattern count and a geometric
 series with ratio at most one half.
*. Actual fat components produce witnesses in the same
 reference tiling. The matching marginal is the full physical fiber
 partition, so averaging applies the reference witness tail directly.
-/
