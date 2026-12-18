-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesSpatialActivity
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # The thin coefficient bound on the pinned torus spatial carrier -/

@[expose] public section

open Classical Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- A single uniform thin-node factor, from the two external weighted torus kernel bounds
and the twisted-grid Gram constant (the proof of Theorem 5.15 [`thm:torus-first-step`]). The labelled thin coefficient includes
the actual edge factors. The source radius contributes to the node factor. -/
theorem torusFirstTrees_thinSpatialEnvelope_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (cutoff : TorusFirstStepCutoff) (sourceWeight ρ : ℝ) (hs : 0 ≤ sourceWeight)
    (hρ : 0 ≤ ρ) :
    ∃ a K : ℝ, 0 < a ∧ 1 ≤ K ∧
    ∀ (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
    ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      ∀ (T : RGTorusShape) (hT : T ∈ D.tori)
        (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
        (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ)
        (phase : rgPeriodLattice T.basis → ℂ) (hphase : ∀ γ, ‖phase γ‖ = 1)
        (jBlack jWhite : Fin 2) (P : RGTorusPattern T),
        let data := torusFirstTreesActualSpatialPatternData D β ξ hT cutoff.cutoff.weights y A
          cutoff phase jBlack jWhite
        let thin := { data with coefficient := fun Q =>
          rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cutoff.cutoff.weights y Q *
            rgTorusPatternSourceMultiplier Q A }
        torusFirstTreesSpatialCenteredEnvelope cutoff.cutoff sourceWeight a thin P ≤
          (K * rgFermionThinRate D β) ^ (2 * rgTorusPatternSize P) ∧
        torusFirstTreesSpatialPatternActivity cutoff.cutoff sourceWeight a thin P ≤
          ENNReal.ofReal ((K * rgFermionThinRate D β) ^ (2 * rgTorusPatternSize P)) := by
  obtain ⟨_, a, _, ha, _, hext, _⟩ := torusFirstStep_twistedKernels_node cutoff
  let cost (j : Fin 2) := sourceWeight * firstStepPlanarWeightedNorm a
    (firstIntegrationExternalKernel cutoff.cutoff.weights cutoff.profile.toFun
      (2 * cutoff.cutoff.d.1) j)
  let gram := max 1 (Real.sqrt (torusFirstTreesSpatialGramConstant cutoff.cutoff))
  let L := max 1 (max (cost 0) (cost 1) + gram)
  have hL : 1 ≤ L := le_max_left _ _
  have hcost (j : Fin 2) : cost j + gram ≤ L := by
    have hj : cost j ≤ max (cost 0) (cost 1) := by fin_cases j <;> simp
    exact (add_le_add_left hj gram).trans (le_max_right _ _)
  have hρexp : 1 ≤ Real.exp ρ := Real.one_le_exp_iff.mpr hρ
  refine ⟨a, L * Real.exp ρ, ha, ?_, ?_⟩
  · simpa using mul_le_mul hL hρexp zero_le_one (zero_le_one.trans hL)
  intro β hβ ξ hξ
  obtain ⟨C, hcoeff⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  refine ⟨C, ?_⟩
  intro T hT y hy A hA phase hphase jBlack jWhite P data thin
  let white i := torusFirstTreesSpatialOccurrenceCost (rgPeriodLattice T.basis) a sourceWeight
    (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1 (data.whiteKernel P i)
  let black i := torusFirstTreesSpatialOccurrenceCost (rgPeriodLattice T.basis) a sourceWeight
    (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1 (data.blackKernel P i)
  have hw (i : Fin (rgTorusPatternSize P)) : white i + gram ≤ L := by
    have h := torusFirstTreesActualWhiteExternalCost_le_planar D β ξ hT cutoff.cutoff.weights y A
      cutoff phase jBlack jWhite P i sourceWeight a hs ha.le (hext jWhite) hphase
    exact (add_le_add_left h gram).trans (hcost jWhite)
  have hb (i : Fin (rgTorusPatternSize P)) : black i + gram ≤ L := by
    have h := torusFirstTreesActualBlackExternalCost_le_planar D β ξ hT cutoff.cutoff.weights y A
      cutoff phase jBlack jWhite P i sourceWeight a hs ha.le (hext jBlack) hphase
    exact (add_le_add_left h gram).trans (hcost jBlack)
  let rate := rgFermionThinRate D β
  have hrate : 0 ≤ rate := (Real.exp_pos _).le
  have hcoef := (hcoeff T hT cutoff.cutoff.weights y hy P).1
  rw [rgTorusPatternSupport_card] at hcoef
  have hmark := rgTorusPatternSourceMultiplier_norm_le P A P.1 ρ
    (fun e _ => hA e) (fun _ he hne => (hne he).elim)
  rw [Finset.inter_self] at hmark
  have hmark' : ‖rgTorusPatternSourceMultiplier P A‖ ≤
      Real.exp ρ ^ (2 * rgTorusPatternSize P) := by
    rw [← Real.exp_nat_mul]
    apply hmark.trans (Real.exp_le_exp.mpr _)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    change ρ * (P.1.card : ℝ) ≤ 2 * (P.1.card : ℝ) * ρ
    nlinarith [mul_nonneg hρ (Nat.cast_nonneg (α := ℝ) P.1.card)]
  have hthin : ‖thin.coefficient P‖ ≤ (rate * Real.exp ρ) ^ (2 * rgTorusPatternSize P) := by
    change ‖rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cutoff.cutoff.weights y P *
      rgTorusPatternSourceMultiplier P A‖ ≤ _
    rw [norm_mul, mul_pow]
    exact mul_le_mul hcoef hmark' (norm_nonneg _) (pow_nonneg hrate _)
  have hmain : torusFirstTreesSpatialCenteredEnvelope cutoff.cutoff sourceWeight a thin P ≤
      (L * Real.exp ρ * rate) ^ (2 * rgTorusPatternSize P) := by
    change ‖thin.coefficient P‖ * firstNodeOccurrenceEnvelope white (fun _ => gram)
      black (fun _ => gram) ≤ _
    rw [mul_right_comm L, mul_assoc L]
    exact firstNode_thin_envelope_le_of_costs white (fun _ => gram) black (fun _ => gram)
      L (rate * Real.exp ρ) (thin.coefficient P) (zero_le_one.trans hL)
      (mul_nonneg hrate (Real.exp_pos _).le)
      (fun i => torusFirstTreesSpatialOccurrenceCost_nonneg _ _ _ hs _ _)
      (fun _ => zero_le_one.trans (le_max_left 1 _))
      (fun i => torusFirstTreesSpatialOccurrenceCost_nonneg _ _ _ hs _ _)
      (fun _ => zero_le_one.trans (le_max_left 1 _)) hw hb hthin
  exact ⟨hmain, (torusFirstTreesSpatialPatternActivity_le_centeredEnvelope
    cutoff.cutoff sourceWeight a hs thin P).trans (ENNReal.ofReal_le_ofReal hmain)⟩

/-- Sum actual rooted torus patterns by lozenge count. This keeps the thin/fat union
count from the R2 split, because the truncated thin part can be nonzero on a fat pattern.
The bin for size zero is empty (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_thinRootedSum_le_sizeSeries
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (activity : RGTorusPattern T → ℝ≥0∞) (bound : ℕ → ℝ≥0∞)
    (hbound : ∀ P, activity P ≤ bound (rgTorusPatternSize P)) :
    (∑' P, if root ∈ rgTorusPatternSupport P then activity P else 0) ≤
      ∑' m : ℕ, if m = 0 then 0 else
        ENNReal.ofReal ((D.C₀ : ℝ) ^ m +
          Real.exp ((D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) * m)) * bound m := by
  classical
  let S (m : ℕ) := rgTorusRootedPatterns T root m (fun _ => True)
  rw [← ENNReal.tsum_fiberwise _ (rgTorusPatternSize (T := T))]
  apply ENNReal.tsum_le_tsum
  intro m
  let Fiber := (rgTorusPatternSize (T := T)) ⁻¹' ({m} : Set ℕ)
  let R : Set Fiber := {P | root ∈ rgTorusPatternSupport P.val}
  let e : R ≃ S m :=
    { toFun := fun P => ⟨P.val.val, P.val.property, trivial, P.property⟩
      invFun := fun P => ⟨⟨P.val, P.property.1⟩, P.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hroot :
      (∑' P : Fiber, if root ∈ rgTorusPatternSupport P.val then activity P.val else 0) =
        ∑' P : S m, activity P.val := by
    calc
      _ = ∑' P : R, activity P.val.val := by
        rw [tsum_subtype R (fun P : Fiber => activity P.val)]
        apply tsum_congr
        intro P
        by_cases h : root ∈ rgTorusPatternSupport P.val <;>
          simp [R, h]
      _ = _ := e.tsum_eq (fun P => activity P.val)
  change (∑' P : Fiber, if root ∈ rgTorusPatternSupport P.val then activity P.val else 0) ≤ _
  rw [hroot]
  by_cases hm : m = 0
  · subst m
    have : IsEmpty (S 0) := ⟨fun P =>
      (Nat.ne_of_gt (Finset.card_pos.mpr P.val.property.1)) P.property.1⟩
    simp
  simp only [hm, ite_false]
  classical
  let : Fintype (S m) := Fintype.ofFinite _
  calc
    (∑' P : S m, activity P.val) ≤ ∑' _ : S m, bound m :=
      ENNReal.tsum_le_tsum (fun P => (hbound P.val).trans_eq
        (congrArg bound P.property.1))
    _ = (Fintype.card (S m) : ℝ≥0∞) * bound m := by
      simp [tsum_fintype, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      rw [Set.fintypeCard_eq_ncard]
      have hS : S m = rgTorusRootedPatterns T root m (fun P =>
          D.torusThin β ξ T hT P ∨ D.torusFat β ξ T hT P) := by
        ext P
        simp [S, rgTorusRootedPatterns, D.torus_classified β hβ ξ hξ T hT P]
      rw [hS]
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (C.torus_thin_root_count T hT root m)

/-- The rooted sum of torus thin activities has the source rate, uniformly in the
active temperature slices, each admitted torus and every root. -/
theorem torusFirstTrees_thinRootedSum_expBound_indexed
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (K v : ℝ) (hK : 1 ≤ K) (hv : 0 ≤ v) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori)
          (activity : RGTorusPattern T → ℝ≥0∞),
          (∀ P, activity P ≤ ENNReal.ofReal
            ((K * rgFermionThinRate D β) ^ (2 * rgTorusPatternSize P))) →
          ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' P, if root ∈ rgTorusPatternSupport P then activity P *
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
            else 0) ≤ ENNReal.ofReal (C₁ * Real.exp (-F.c₀ * Real.rpow β (2/5))) := by
  let H := max (F.C₀ : ℝ) (Real.exp (1 + F.shapeConstant))
  have hH : 0 < H := (Real.exp_pos _).trans_le (le_max_right _ _)
  let rate (β : ℝ) := Real.exp (-F.c₀ * Real.rpow β (2/5) / 2)
  have hrate : Tendsto rate atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop
        (div_pos F.c₀_pos (by norm_num : (0 : ℝ) < 2)))
    convert h using 1
    ext β
    dsimp [rate, Function.comp_def]
    congr 1
    ring
  let q (β : ℝ) := H * ((K * rate β) ^ 2 * Real.exp (2 * v))
  have hq (β : ℝ) : 0 ≤ q β := by
    exact mul_nonneg hH.le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hlim : Tendsto q atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => H * ((K * x) ^ 2 * Real.exp (2 * v))) 0 := by
      fun_prop
    simpa [q, Function.comp_def] using hcont.tendsto.comp hrate
  have hqsmall := (tendsto_order.1 hlim).2 (1/2) (by norm_num)
  have hesmall := (tendsto_order.1 F.epsilon_tendsto_zero).2 1 zero_lt_one
  let C₁ := 4 * H * K ^ 2 * Real.exp (2 * v)
  refine ⟨C₁, by dsimp [C₁]; positivity, ?_⟩
  filter_upwards [hqsmall, hesmall, eventually_ge_atTop (0 : ℝ)] with β hsmall heps hβ₀
  intro D hβ ξ hξ C T hT activity hactivity root
  have hrateβ : rgFermionThinRate D β ≤ rate β := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right (F.c₀_bound β hβ) (Real.rpow_nonneg hβ₀ (2/5))
    dsimp [rgFermionThinRate, rate]
    linarith
  let r := (K * rate β) ^ 2 * Real.exp (2 * v)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let b (m : ℕ) := ENNReal.ofReal (r ^ m)
  have hterm (P : RGTorusPattern T) :
      activity P *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) ≤
      b (rgTorusPatternSize P) := by
    rw [firstTreeExpWeight_ofReal v hv, rgTorusPatternSupport_card]
    have hbase : 0 ≤ K * rate β :=
      mul_nonneg (zero_le_one.trans hK) (Real.exp_pos _).le
    have henv := (hactivity P).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hK) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hrateβ (zero_le_one.trans hK)) _))
    apply (mul_le_mul_of_nonneg_right henv bot_le).trans_eq
    rw [← ENNReal.ofReal_mul (pow_nonneg hbase _)]
    congr 1
    have hexp : v * ((2 * rgTorusPatternSize P : ℕ) : ℝ) =
        (rgTorusPatternSize P : ℝ) * (2 * v) := by
      push_cast
      ring
    rw [pow_mul, hexp, Real.exp_nat_mul, ← mul_pow]
  apply (torusFirstTrees_thinRootedSum_le_sizeSeries D β hβ ξ hξ C T hT root _ b hterm).trans
  let Q := ENNReal.ofReal (q β)
  have hQ : Q ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc
      Q ≤ ENNReal.ofReal (2⁻¹ : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
  have hscale : (1 : ℝ) ≤ ((T.scale : ℕ) : ℝ) := by exact_mod_cast T.scale.pos
  have hentropy : Real.exp (D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) ≤ H := by
    apply (Real.exp_le_exp.mpr _).trans (le_max_right _ _)
    have hdiv : D.shapeConstant / ((T.scale : ℕ) : ℝ) ≤ D.shapeConstant := by
      exact div_le_self D.shapeConstant_pos.le hscale
    change (F.slice β).epsilon β < 1 at heps
    linarith [F.shapeConstant_bound β hβ]
  calc
    _ ≤ ∑' m : ℕ, if m = 0 then 0 else 2 * Q ^ m := by
      apply ENNReal.tsum_le_tsum
      intro m
      split_ifs
      · rfl
      · unfold b Q
        have hpos : 0 ≤ (D.C₀ : ℝ) ^ m +
            Real.exp ((D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) * m) :=
          add_nonneg (pow_nonneg D.C₀_pos.le _) (Real.exp_pos _).le
        rw [← ENNReal.ofReal_mul hpos, ← ENNReal.ofReal_pow (hq β),
          ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm (D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)),
          Real.exp_nat_mul, show q β = H * r by rfl, mul_pow H r]
        have hcount :
            (D.C₀ : ℝ) ^ m +
              Real.exp (D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) ^ m ≤
              2 * H ^ m := by
          have hC : (D.C₀ : ℝ) ≤ H :=
            (F.C₀_bound β hβ).trans (le_max_left _ _)
          linarith [pow_le_pow_left₀ D.C₀_pos.le hC m,
            pow_le_pow_left₀ (Real.exp_pos _).le hentropy m]
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcount (pow_nonneg hr m)
    _ = ∑' m : ℕ, 2 * Q ^ (m + 1) := by
      rw [tsum_eq_zero_add' ENNReal.summable]
      simp
    _ ≤ ∑' m : ℕ, (2 * Q) * ((2 : ℝ≥0∞)⁻¹) ^ m := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [pow_succ', ← mul_assoc]
      gcongr
    _ = 4 * Q := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      ring
    _ = ENNReal.ofReal (C₁ * Real.exp (-F.c₀ * Real.rpow β (2/5))) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      unfold C₁ q rate
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf

/-- The rooted sum of torus thin activities has the source rate, uniformly in the
admissible torus, the root and any activity with the thin per-node envelope. -/
theorem torusFirstTrees_thinRootedSum_expBound
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (K v : ℝ) (hK : 1 ≤ K) (hv : 0 ≤ v) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori)
          (activity : RGTorusPattern T → ℝ≥0∞),
          (∀ P, activity P ≤ ENNReal.ofReal
            ((K * rgFermionThinRate D β) ^ (2 * rgTorusPatternSize P))) →
          ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' P, if root ∈ rgTorusPatternSupport P then activity P *
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
            else 0) ≤ ENNReal.ofReal (C₁ * Real.exp (-D.c₀ * Real.rpow β (2/5))) :=
  torusFirstTrees_thinRootedSum_expBound_indexed (TemperatureIndexedFamily.constant D) K v hK hv

/-- The actual pinned thin node contributes the source rate to the torus rooted criterion
on any fixed source polydisc. The constants are fixed before the inverse temperature,
the torus, the twist and the source set (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_actualThinSpatialRootedSum_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (cutoff : TorusFirstStepCutoff) (sourceWeight ρ v : ℝ)
    (hs : 0 ≤ sourceWeight) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) :
    ∃ a C₁ : ℝ, 0 < a ∧ 0 < C₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
        ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori)
          (y : Fin 3 → ℂ) (_hy : ∀ j, ‖y j‖ = 1)
          (A : RGTorusEdgeOrbit T → ℂ) (_hA : ∀ e, ‖A e‖ ≤ ρ)
          (phase : rgPeriodLattice T.basis → ℂ) (_hphase : ∀ γ, ‖phase γ‖ = 1)
          (jBlack jWhite : Fin 2)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)),
          let data := torusFirstTreesActualSpatialPatternData D β ξ hT cutoff.cutoff.weights y A
            cutoff phase jBlack jWhite
          let thin := { data with coefficient := fun P =>
            rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cutoff.cutoff.weights y P *
              rgTorusPatternSourceMultiplier P A }
          (∑' P, if root ∈ rgTorusPatternSupport P then
            torusFirstTreesSpatialPatternActivity cutoff.cutoff sourceWeight a thin P *
              TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
                (rgTorusPatternSupport P) else 0) ≤
            ENNReal.ofReal (C₁ * Real.exp (-D.c₀ * Real.rpow β (2/5))) := by
  obtain ⟨a, K, ha, hK, hpoint⟩ := torusFirstTrees_thinSpatialEnvelope_le D cutoff
    sourceWeight ρ hs hρ
  obtain ⟨C₁, hC₁, hroot⟩ := torusFirstTrees_thinRootedSum_expBound D K v hK hv
  refine ⟨a, C₁, ha, hC₁, ?_⟩
  filter_upwards [hroot] with β hroot
  intro hβ ξ hξ
  obtain ⟨C, hthin⟩ := hpoint β hβ ξ hξ
  refine ⟨C, ?_⟩
  intro T hT y hy A hA phase hphase jBlack jWhite root data thin
  exact hroot hβ ξ hξ C T hT (torusFirstTreesSpatialPatternActivity cutoff.cutoff sourceWeight a thin)
    (fun P => (hthin T hT y hy A hA phase hphase jBlack jWhite P).2) root

/-- The centered thin envelope contributes the same rate to the rooted criterion
on any fixed source polydisc. The constants are fixed before the inverse temperature,
the torus, the twist and the source set (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_actualThinCenteredRootedSum_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (cutoff : TorusFirstStepCutoff) (sourceWeight ρ v : ℝ)
    (hs : 0 ≤ sourceWeight) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) :
    ∃ a C₁ : ℝ, 0 < a ∧ 0 < C₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
        ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori)
          (y : Fin 3 → ℂ) (_hy : ∀ j, ‖y j‖ = 1)
          (A : RGTorusEdgeOrbit T → ℂ) (_hA : ∀ e, ‖A e‖ ≤ ρ)
          (phase : rgPeriodLattice T.basis → ℂ) (_hphase : ∀ γ, ‖phase γ‖ = 1)
          (jBlack jWhite : Fin 2)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)),
          let data := torusFirstTreesActualSpatialPatternData D β ξ hT cutoff.cutoff.weights y A
            cutoff phase jBlack jWhite
          let thin := { data with coefficient := fun P =>
            rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cutoff.cutoff.weights y P *
              rgTorusPatternSourceMultiplier P A }
          (∑' P, if root ∈ rgTorusPatternSupport P then
            ENNReal.ofReal (torusFirstTreesSpatialCenteredEnvelope cutoff.cutoff sourceWeight a thin P) *
              TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
                (rgTorusPatternSupport P) else 0) ≤
            ENNReal.ofReal (C₁ * Real.exp (-D.c₀ * Real.rpow β (2/5))) := by
  obtain ⟨a, K, ha, hK, hpoint⟩ := torusFirstTrees_thinSpatialEnvelope_le D cutoff
    sourceWeight ρ hs hρ
  obtain ⟨C₁, hC₁, hroot⟩ := torusFirstTrees_thinRootedSum_expBound D K v hK hv
  refine ⟨a, C₁, ha, hC₁, ?_⟩
  filter_upwards [hroot] with β hroot
  intro hβ ξ hξ
  obtain ⟨C, hthin⟩ := hpoint β hβ ξ hξ
  refine ⟨C, ?_⟩
  intro T hT y hy A hA phase hphase jBlack jWhite root data thin
  exact hroot hβ ξ hξ C T hT
    (fun P => ENNReal.ofReal (torusFirstTreesSpatialCenteredEnvelope cutoff.cutoff sourceWeight a thin P))
    (fun P => ENNReal.ofReal_le_ofReal (hthin T hT y hy A hA phase hphase jBlack jWhite P).1) root

end TiltedIsing.Impl.RG

end
