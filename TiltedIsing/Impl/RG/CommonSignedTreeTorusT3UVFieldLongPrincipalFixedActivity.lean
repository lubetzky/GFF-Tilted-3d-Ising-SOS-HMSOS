-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityScale
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalFatRadius
import Mathlib.Tactic

/-! # Principal pressure activity with a fixed torus-size threshold -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped ENNReal Topology Classical

private theorem principalFatRootedSum_of_fixedSizeFloor
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (κ v : ℝ) (hκ : 0 < κ) (hv : 0 ≤ v) (hgap : 2 * v < κ) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
          ∀ (activity : RGTorusPattern T → ℝ≥0∞),
          (∀ P, C.torusFatPart T hT P = 0 → activity P = 0) →
          (∀ P, activity P ≤
            ENNReal.ofReal (Real.exp (-κ * rgTorusPatternSize P))) →
          ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' P, if root ∈ rgTorusPatternSupport P then
            activity P * TiltedIsing.Impl.rootedTreeExpWeight
              (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) ≤
            ENNReal.ofReal (K * Real.exp (-(κ - 2 * v) / 4 * D.fatSize β)) := by
  let margin := (κ - 2 * v) / 4
  have hmargin : 0 < margin := by dsimp [margin]; linarith
  let q := Real.exp (-margin)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hmargin)
  obtain ⟨N, hN⟩ := exists_nat_gt (F.shapeConstant / margin)
  refine ⟨(1 - q)⁻¹, N, inv_pos.mpr (sub_pos.mpr hq₁), ?_⟩
  filter_upwards [(tendsto_order.1 F.epsilon_tendsto_zero).2 margin hmargin] with β hε
  intro D hβ
  intro ξ hξ C T hT hTlarge activity hzero hactivity root
  have hs : D.shapeConstant / margin < (T.scale : ℝ) :=
    ((div_le_div_of_nonneg_right (F.shapeConstant_bound β hβ) hmargin.le).trans_lt hN).trans_le
      (by exact_mod_cast hTlarge)
  have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hentropy : D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤ 2 * margin := by
    have h := (div_lt_iff₀ hmargin).mp hs
    have h' := (div_lt_iff₀ hscale).mpr (by simpa [mul_comm] using h :
      D.shapeConstant < margin * (T.scale : ℝ))
    linarith
  let weight (P : RGTorusPattern T) := activity P *
    TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
  let R (m : ℕ) := rgTorusRootedPatterns T root m (fun P => C.torusFatPart T hT P ≠ 0)
  let E := fun m : ℕ => ENNReal.ofReal (Real.exp (-margin * D.fatSize β) * q ^ m)
  rw [← ENNReal.tsum_fiberwise _ (rgTorusPatternSize (T := T))]
  calc
    _ ≤ ∑' m : ℕ, E m := by
      apply ENNReal.tsum_le_tsum
      intro m
      let Fiber := (rgTorusPatternSize (T := T)) ⁻¹' ({m} : Set ℕ)
      let Good : Set Fiber := {P | root ∈ rgTorusPatternSupport P.val ∧
        C.torusFatPart T hT P.val ≠ 0}
      let e : Good ≃ R m :=
        { toFun := fun P => ⟨P.val.val, P.val.property, P.property.2, P.property.1⟩
          invFun := fun P => ⟨⟨P.val, P.property.1⟩, P.property.2.2, P.property.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsum : (∑' P : Fiber, if root ∈ rgTorusPatternSupport P.val then
          weight P.val else 0) = ∑' P : R m, weight P.val := by
        calc
          _ = ∑' P : Good, weight P.val.val := by
            rw [tsum_subtype Good (fun P : Fiber => weight P.val)]
            apply tsum_congr
            intro P
            by_cases ht : root ∈ rgTorusPatternSupport P.val <;>
              by_cases hP : C.torusFatPart T hT P.val = 0 <;>
              simp [Good, ht, hP, weight, hzero]
          _ = _ := e.tsum_eq (fun P => weight P.val)
      change (∑' P : Fiber, if root ∈ rgTorusPatternSupport P.val then
        weight P.val else 0) ≤ E m
      rw [hsum]
      by_cases hm : D.fatSize β ≤ (m : ℝ)
      · let : Fintype (R m) := Fintype.ofFinite _
        have hsubset : R m ⊆ rgTorusRootedPatterns T root m (fun P => D.torusFat β ξ T hT P) :=
          fun P hP => ⟨hP.1, C.torus_fat_support T hT P hP.2.1, hP.2.2⟩
        have hcount := Set.ncard_le_ncard hsubset (Set.toFinite _)
        have hcast : ((R m).ncard : ℝ) ≤
            ((rgTorusRootedPatterns T root m (fun P => D.torusFat β ξ T hT P)).ncard : ℝ) :=
          by exact_mod_cast hcount
        have hcard := hcast.trans (D.torus_fat_root_count β hβ ξ hξ T hT root m)
        calc
          _ ≤ ∑' _ : R m, ENNReal.ofReal (Real.exp ((-κ + 2 * v) * m)) := by
            apply ENNReal.tsum_le_tsum
            intro P
            unfold weight
            rw [firstTreeExpWeight_ofReal v hv, rgTorusPatternSupport_card, P.property.1]
            apply (mul_le_mul_of_nonneg_right (hactivity P.val) bot_le).trans_eq
            rw [P.property.1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            push_cast
            ring
          _ = ((R m).ncard : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((-κ + 2 * v) * m)) := by
            simp [tsum_fintype, nsmul_eq_mul, Set.fintypeCard_eq_ncard]
          _ ≤ E m := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            apply (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans
            dsimp only [E, q]
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
            dsimp [margin] at hentropy ⊢
            nlinarith [mul_le_mul_of_nonneg_right hentropy hn, mul_le_mul_of_nonneg_left hm hmargin.le]
      · have : IsEmpty (R m) := ⟨fun P => hm (P.property.1 ▸
          C.torus_fat_size T hT P.val P.property.2.1)⟩
        simp
    _ = ENNReal.ofReal ((1 - q)⁻¹ * Real.exp (-margin * D.fatSize β)) := by
      have hqabs : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq] using hq₁
      have hseries : Summable (fun m : ℕ => Real.exp (-margin * D.fatSize β) * q ^ m) :=
        (summable_geometric_of_norm_lt_one hqabs).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hseries,
        tsum_mul_left, tsum_geometric_of_lt_one hq.le hq₁, mul_comm]
    _ = _ := by
      have hsign : -margin = -(κ - 2 * v) / 4 := by dsimp [margin]; ring
      rw [hsign]

/-- The empty-source pressure charts and the support-tree activity bounds
share a torus-size threshold fixed before temperature. -/
theorem uvUnaryTorusPatchActivity_rooted_decay_of_fixedSizeFloor
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p η M σ : ℝ} (hp : 0 < p) (hη : 0 < η) (hηp : η ≤ p/16)
    (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hσp : σ ≤ p/4) :
    ∃ (Kthin Kfat : ℝ) (N : ℕ), 0 < Kthin ∧ 0 < Kfat ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori), N ≤ T.scale →
            ∀ (w : LiquidHoneycombWeights), p ≤ freeDimerPressure w →
            ∃ chart : ∀ x : TorusFirstTreesInput T ∅, Bool →
                TorusFirstTreesInputChart (torusFirstTreesInputPattern x),
              ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                (∀ x tag, vacuumTorusEndpointSplitMass Q hT w y tag x ≠ 0 →
                  ‖((chart x tag).patchMatrix w y).det‖ ≠ 0) ∧
                ∀ z, (∑' x : TorusFirstTreesInput T ∅,
                  if z ∈ torusFirstTreesInputSupport x then
                    (ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
                      ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x)) *
                      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p/16))
                        (torusFirstTreesInputSupport x)
                  else 0) ≤ ENNReal.ofReal (Kthin * Real.exp (-F.c₀ * Real.rpow β (2/5)) +
                    Kfat * Real.exp (-(3*p/32) * D.fatSize β)) := by
  let v := p/16
  let A := 1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)
  have hv : 0 < v := by unfold v; positivity
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  let δ := p / (16 * (1+Real.log A))
  have hlog := Real.log_nonneg hA
  have hδ : 0 < δ := div_pos hp (by positivity)
  have hδlog : δ * (1+Real.log A) = p/16 := by unfold δ; field_simp
  let K := Real.exp (σ+η) * A
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hA
  obtain ⟨Kthin,hKt,hthinBound⟩ := torusFirstTrees_thinRootedSum_expBound_indexed F K v hK hv.le
  obtain ⟨Kfat,N₂,hKf,hfatBound⟩ :=
    principalFatRootedSum_of_fixedSizeFloor F (p/2) v
      (by positivity) hv.le (by dsimp [v]; linarith)
  have heps := (tendsto_order.1 F.epsilon_tendsto_zero).2 (p/32) (by positivity)
  obtain ⟨N₁, hpacks⟩ := uvPrincipal_fatCharts_eventually_of_fixedRadius F hexistence hparity δ hδ
  refine ⟨Kthin,Kfat,max N₁ N₂,hKt,hKf,?_⟩
  filter_upwards [heps,hpacks,hthinBound,hfatBound] with β heps hpacks hthinBound hfatBound
  intro D hβ
  intro ξ hξ Q T hT hN w hw
  let J : Finset (RGTorusEdgeOrbit T) := ∅
  let ordinary (x : TorusFirstTreesInput T J) := TorusFirstTreesInputChart.ordinary (torusFirstTreesInputPattern x)
  let fat (P : RGTorusPattern T) : TorusFirstTreesInputChart P :=
    if h : Q.torusFatPart T hT P ≠ 0 then
      (hpacks hβ w ξ hξ Q T hT ((le_max_left _ _).trans hN) P h).choose
    else TorusFirstTreesInputChart.ordinary P
  let chart (x : TorusFirstTreesInput T J) (tag : Bool) : TorusFirstTreesInputChart (torusFirstTreesInputPattern x) :=
    match x with
    | .inl P => if tag then fat P else ordinary (.inl P)
    | .inr e => ordinary (.inr e)
  refine ⟨chart,?_⟩
  intro y hy₀ hy₁ hy₂
  let det (x : TorusFirstTreesInput T J) (tag : Bool) := ‖((chart x tag).patchMatrix w y).det‖
  let coeff (x : TorusFirstTreesInput T J) (tag : Bool) := vacuumTorusEndpointSplitMass Q hT w y tag x
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hfat (P : RGTorusPattern T) (h : Q.torusFatPart T hT P ≠ 0) :
      (Fintype.card (fat P).selected.Residual : ℝ) ≤ δ * P.1.card ∧
        Real.exp ((p-δ)*P.1.card) ≤ ‖((fat P).patchMatrix w y).det‖ := by
    have hs := (hpacks hβ w ξ hξ Q T hT ((le_max_left _ _).trans hN) P h).choose_spec
    have hgain := hs.2.2 y hy₀ hy₁ hy₂
    unfold fat
    rw [dite_eq_left h]
    exact ⟨hs.1,(Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (sub_le_sub_right hw _) (Nat.cast_nonneg _))).trans hgain⟩
  have hfat0 (P : RGTorusPattern T) (h : Q.torusFatPart T hT P = 0) :
      coeff (.inl P) true = 0 := by simp [coeff, vacuumTorusEndpointSplitMass, rgTorusLabelledFatCoefficient, h]
  have hord (x : TorusFirstTreesInput T J) : ‖((ordinary x).patchMatrix w y).det‖ = 1 := by
    unfold ordinary
    rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one, norm_one]
  have hdet : ∀ x tag, coeff x tag ≠ 0 → det x tag ≠ 0 := by
    intro x tag hn
    rcases x with P | e <;> cases tag
    · exact fun h => one_ne_zero ((hord (.inl P)).symm.trans h)
    · have hP : Q.torusFatPart T hT P ≠ 0 := fun h => hn (hfat0 P h)
      exact ne_of_gt ((Real.exp_pos _).trans_le (hfat P hP).2)
    · exact fun h => one_ne_zero ((hord (.inr e)).symm.trans h)
    · exact fun h => one_ne_zero ((hord (.inr e)).symm.trans h)
  let part x tag := ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
    ENNReal.ofReal (coeff x tag / det x tag *
      (Real.exp (η * ((chart x tag).n : ℝ)) *
        A^(Fintype.card (chart x tag).selected.Residual)))
  have hpart (x : TorusFirstTreesInput T J) (tag : Bool) :
      part x tag = vacuumTorusReservedEndpointCost σ η M (chart x tag).n
        (Fintype.card (chart x tag).selected.Residual) (coeff x tag) (det x tag) := by
    have hn : (chart x tag).n = vacuumTorusInputSize x := by
      norm_cast
      rcases x with P | e
      · change ((chart (.inl P) tag).n : ℝ) = (P.1.card : ℝ)
        exact_mod_cast (chart (.inl P) tag).size_eq
      · rw [(chart (.inr e) tag).size_eq]
        simp [torusFirstTreesInputPattern, torusFirstTreesFreeSourcePattern, vacuumTorusInputSize]
    unfold part vacuumTorusReservedEndpointCost A
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hn]
  let thin (P : RGTorusPattern T) := part (.inl P) false
  let fatMass (P : RGTorusPattern T) := part (.inl P) true
  have hparts := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  obtain ⟨Q',hparts⟩ := hparts
  have hThin (P : RGTorusPattern T) : Q.torusThinPart T hT P = Q'.torusThinPart T hT P := by
    rw [Q.torus_thin_part_definition T hT P,Q'.torus_thin_part_definition T hT P]
  have hFat (P : RGTorusPattern T) : Q.torusFatPart T hT P = Q'.torusFatPart T hT P := by
    rw [Q.torus_fat_part_definition T hT P,Q'.torus_fat_part_definition T hT P]
  have hthin (P : RGTorusPattern T) :
      thin P ≤ ENNReal.ofReal ((K * rgFermionThinRate D β)^(2*rgTorusPatternSize P)) := by
    change part (.inl P) false ≤ _
    rw [hpart]
    have he : (chart (.inl P) false).n = rgTorusPatternSize P := (chart (.inl P) false).size_eq
    have hcoef : coeff (.inl P) false ≤ rgFermionThinRate D β^(2*rgTorusPatternSize P) := by
      simp only [coeff, vacuumTorusEndpointSplitMass, Bool.false_eq_true, ite_false,
        rgTorusLabelledThinCoefficient, hThin]
      have h := (hparts T hT w y hy P).1
      rw [rgTorusPatternSupport_card] at h
      exact h
    let bad := Fintype.card (chart (.inl P) false).selected.Residual
    change vacuumTorusReservedEndpointCost σ η M (chart (.inl P) false).n bad _ _ ≤ _
    rw [he, show det (.inl P) false = 1 from hord _]
    have hb : bad ≤ (chart (.inl P) false).n := by simp only [bad]; exact Fintype.card_subtype_le _ |>.trans_eq (Fintype.card_fin _)
    exact vacuumTorusReservedEndpointCost_thin_le hη hσ (Real.exp_nonneg _) (hb.trans_eq he) hcoef
  have hzero (P : RGTorusPattern T) (h : Q.torusFatPart T hT P = 0) : fatMass P = 0 := by
    simp [fatMass, part, hfat0 P h]
  have hfatMass (P : RGTorusPattern T) : fatMass P ≤ ENNReal.ofReal (Real.exp (-(p/2)*rgTorusPatternSize P)) := by
    by_cases hn : Q.torusFatPart T hT P = 0
    · rw [hzero P hn]
      exact bot_le
    have he : (fat P).n = rgTorusPatternSize P := (fat P).size_eq
    have hcoef : coeff (.inl P) true ≤ Real.exp (2 * D.epsilon β * rgTorusPatternSize P) := by
      simp only [coeff, vacuumTorusEndpointSplitMass, ite_true, rgTorusLabelledFatCoefficient, hFat]
      have h := (hparts T hT w y hy P).2
      rw [rgTorusPatternSupport_card, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h.trans_eq (by ring_nf)
    change part (.inl P) true ≤ _
    rw [hpart]
    let bad := Fintype.card (fat P).selected.Residual
    change vacuumTorusReservedEndpointCost σ η M (fat P).n bad _ _ ≤ _
    rw [he]
    exact vacuumTorusReservedEndpointCost_fat_le hη (norm_nonneg _) hcoef (hfat P hn).2 (hfat P hn).1
      (by
        change σ + η + 2 * (F.slice β).epsilon β + δ*(1+Real.log A) ≤ p/2
        linarith only [hσp,heps,hδlog,hηp,hp])
  refine ⟨hdet, ?_⟩
  intro z
  have ht := hthinBound hβ ξ hξ Q T hT thin hthin z
  have hf := hfatBound hβ ξ hξ Q T hT ((le_max_right _ _).trans hN) fatMass hzero hfatMass z
  have hmargin : -(p/2 - 2*v)/4 = -(3*p/32) := by dsimp [v]; ring
  rw [hmargin] at hf
  rw [ENNReal.ofReal_add (mul_nonneg hKt.le (Real.exp_nonneg _))
    (mul_nonneg hKf.le (Real.exp_nonneg _))]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  letI : IsEmpty {e // e ∈ J} := ⟨fun e => Finset.notMem_empty e.val e.property⟩
  conv_lhs =>
    arg 2
    rw [tsum_empty]
  rw [add_zero]
  refine le_trans ?_ (add_le_add ht hf)
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro P
  by_cases hmem : z ∈ rgTorusPatternSupport P
  · have hmem' : z ∈ torusFirstTreesInputSupport (Sum.inl P : TorusFirstTreesInput T J) := hmem
    rw [if_pos hmem', if_pos hmem, if_pos hmem, ← add_mul]
    apply mul_le_mul' _ le_rfl
    have hnonneg tag : 0 ≤ coeff (.inl P) tag / det (.inl P) tag *
        (Real.exp (η * (chart (.inl P) tag).n) *
          A ^ Fintype.card (chart (.inl P) tag).selected.Residual) := by
      have hc : 0 ≤ coeff (.inl P) tag := by cases tag <;> simp [coeff, vacuumTorusEndpointSplitMass]
      positivity
    unfold uvUnaryTorusPatchActivity
    rw [Fintype.sum_bool, ENNReal.ofReal_add (hnonneg true) (hnonneg false), mul_add]
    exact le_of_eq (add_comm (part (.inl P) true) (part (.inl P) false))
  · have hmem' : z ∉ torusFirstTreesInputSupport (Sum.inl P : TorusFirstTreesInput T J) := hmem
    rw [if_neg hmem']
    exact zero_le

/-- Choose the pressure chart and a common moving-scale coefficient for the
literal endpoint factor and fix the required torus size before temperature. -/
theorem uvPrincipalEmpty_rootedActivity_of_fixedSizeFloor
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p η M t u c Bmark Cd cd : ℝ} (hp : 0 < p) (hη : 0 < η) (hηp : η ≤ p/16)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : 0 ≤ u) (hreserve : u + 2*t*(4*Real.exp 4) ≤ p/4)
    (hmark : 0 < Bmark) (hCd : Bmark ≤ Cd)
    (hcdt : cd ≤ F.c₀) (hcdf : cd ≤ (3*p/32)*F.c₀) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ hβ : β ∈ D.betaRange,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori), N ≤ T.scale →
          ∀ (w : LiquidHoneycombWeights), p ≤ freeDimerPressure w →
          ∃ chart : ∀ x : TorusFirstTreesInput T ∅, Bool →
              TorusFirstTreesInputChart (torusFirstTreesInputPattern x),
            ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
              (∀ x tag, vacuumTorusEndpointSplitMass Q hT w y tag x ≠ 0 →
                ‖((chart x tag).patchMatrix w y).det‖ ≠ 0) ∧
              ∀ z, (∑' x : TorusFirstTreesInput T ∅,
                if z ∈ torusFirstTreesInputSupport x then
                  (ENNReal.ofReal (Real.exp ((t*(4*Real.exp 4)) *
                    (physicalTorusOuterWords (fun _ : Fin 1 => x) 0).length)) *
                    (ENNReal.ofReal (Real.exp c * Real.exp (u * vacuumTorusInputSize x)) *
                      ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x))) *
                    TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p/16))
                      (torusFirstTreesInputSupport x)
                else 0) ≤ ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β) := by
  let σ := u + 2*t*(4*Real.exp 4)
  obtain ⟨Kt,Kf,N,hKt,hKf,hcold⟩ := uvUnaryTorusPatchActivity_rooted_decay_of_fixedSizeFloor
    F hexistence hparity hp hη hηp hM (show 0 ≤ σ by dsimp [σ]; positivity) hreserve
  refine ⟨Real.exp c * ((Kt + Kf) / Bmark), N, by positivity, ?_⟩
  filter_upwards [hcold, eventually_ge_atTop (1 : ℝ)] with β hcold hβ₁
  intro D hβ
  intro ξ hξ Q T hT hN w hw
  obtain ⟨chart,hchart⟩ := hcold hβ ξ hξ Q hT hN w hw
  refine ⟨chart, ?_⟩
  intro y hy₀ hy₁ hy₂
  obtain ⟨hdet,hsite⟩ := hchart y hy₀ hy₁ hy₂
  refine ⟨hdet, fun z => ?_⟩
  have hsize := uvPrincipalEmpty_rootedActivity_le_of_sizeReserve
    Q hT w y chart (t := t) (u := u) (c := c) (le_refl σ) z _ (hsite z)
  have hscale := uvPrincipal_rootedDecay_le_movingScale F
    hKt.le hKf.le hp hmark hCd hcdt hcdf hβ hβ₁
  refine hsize.trans ((mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hscale)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg c), ← mul_assoc]

end TiltedIsing.Impl.RG.Packet3
