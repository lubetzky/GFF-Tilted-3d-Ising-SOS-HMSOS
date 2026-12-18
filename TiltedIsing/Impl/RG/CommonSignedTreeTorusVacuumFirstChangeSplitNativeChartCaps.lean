-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFatCharts
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusRootCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusPressureCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptional
import Mathlib.Tactic

/-! # Select common pressure and rooted caps for the actual torus patches -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge
open scoped ENNReal Topology Classical

/-- Select the thin unit patches and the active fat entropy patches on
the original torus inputs. The pressure reserve supplies the actual
rooted activity and branching cap before the torus and twist. -/
theorem vacuumTorusNativeChartCaps_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p M G σ : ℝ} (hp : 0 < p) (hM : 0 ≤ M) (hG : 0 ≤ G) (hσ : 0 ≤ σ) (hσp : σ ≤ p/8) :
    ∃ η v d a : ℝ, 0 < η ∧ 0 < v ∧ 0 < d ∧ 0 < a ∧ a ≤ 1 ∧ η = p/16 ∧
      (4 * (ENNReal.ofReal G * ENNReal.ofReal d / ENNReal.ofReal v) : ℝ≥0∞) ≤ 1/4 ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
            ∀ (w : LiquidHoneycombWeights), p ≤ freeDimerPressure w →
            ∀ J : Finset (RGTorusEdgeOrbit T),
            ∃ chart : ∀ x : TorusFirstTreesInput T J, Bool →
                TorusFirstTreesInputChart (torusFirstTreesInputPattern x),
              ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                let det x tag := ‖((chart x tag).patchMatrix w y).det‖
                let coeff x tag := vacuumTorusEndpointSplitMass Q hT w y tag x
                let charge x := if x.isRight then a else 1
                let activity x := ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
                  ∑ tag, ENNReal.ofReal (charge x * coeff x tag / det x tag *
                    (Real.exp (η * ((chart x tag).n : ℝ)) *
                      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (chart x tag).selected.Residual)))
                (∀ x tag, coeff x tag ≠ 0 → det x tag ≠ 0) ∧
                ∀ x, (∑' z, if x ∈ torusFirstTreesInputSupport z then
                  activity z * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
                    (torusFirstTreesInputSupport z) else 0) ≤ ENNReal.ofReal d := by
  let η := p/16
  let v := p/16
  let A := 1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)
  have hη : 0 < η := by unfold η; positivity
  have hv : 0 < v := by unfold v; positivity
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  let δ := p / (16 * (1+Real.log A))
  have hlog := Real.log_nonneg hA
  have hδ : 0 < δ := div_pos hp (by positivity)
  have hδlog : δ * (1+Real.log A) = p/16 := by unfold δ; field_simp
  let K := Real.exp (σ+η) * A
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hA
  obtain ⟨d,aCap,hd,haCap,hbranch,hroot⟩ :=
    vacuumTreeSplit_torusRootedActivity_eventually_of_packetOneEnvelopes F K (p/2) v G
      hK (by positivity) hv (by unfold v; linarith) hG
  let a := min 1 (aCap/K)
  have hK₀ := zero_lt_one.trans_le hK
  have ha : 0 < a := lt_min one_pos (div_pos haCap hK₀)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haK : a*K ≤ aCap := (le_div_iff₀ hK₀).mp (min_le_right _ _)
  have heps := (tendsto_order.1 F.epsilon_tendsto_zero).2 (p/32) (by positivity)
  have hpacks := coefficientRgTorusFatCharts_uniform_of_externalInputs F hexistence hparity δ hδ
  refine ⟨η,v,d,a,hη,hv,hd,ha,ha₁,rfl,hbranch,?_⟩
  filter_upwards [heps,hpacks,hroot] with β heps hpacks hroot
  intro D hβ
  obtain ⟨N₁,hpacks⟩ := hpacks hβ
  obtain ⟨N₂,hroot⟩ := hroot hβ
  refine ⟨max N₁ N₂,?_⟩
  intro ξ hξ Q T hT hN w hw J
  let ordinary (x : TorusFirstTreesInput T J) := TorusFirstTreesInputChart.ordinary (torusFirstTreesInputPattern x)
  let fat (P : RGTorusPattern T) : TorusFirstTreesInputChart P :=
    if h : Q.torusFatPart T hT P ≠ 0 then
      (hpacks w ξ hξ Q T hT ((le_max_left _ _).trans hN) P h).choose
    else TorusFirstTreesInputChart.ordinary P
  let chart (x : TorusFirstTreesInput T J) (tag : Bool) : TorusFirstTreesInputChart (torusFirstTreesInputPattern x) :=
    match x with
    | .inl P => if tag then fat P else ordinary (.inl P)
    | .inr e => ordinary (.inr e)
  refine ⟨chart,?_⟩
  intro y hy₀ hy₁ hy₂ det coeff charge activity
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hfat (P : RGTorusPattern T) (h : Q.torusFatPart T hT P ≠ 0) :
      (Fintype.card (fat P).selected.Residual : ℝ) ≤ δ * P.1.card ∧
        Real.exp ((p-δ)*P.1.card) ≤ ‖((fat P).patchMatrix w y).det‖ := by
    have hs := (hpacks w ξ hξ Q T hT ((le_max_left _ _).trans hN) P h).choose_spec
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
    ENNReal.ofReal (charge x * coeff x tag / det x tag *
      (Real.exp (η * ((chart x tag).n : ℝ)) *
        A^(Fintype.card (chart x tag).selected.Residual)))
  have hpart (x : TorusFirstTreesInput T J) (tag : Bool) :
      part x tag = vacuumTorusReservedEndpointCost σ η M (chart x tag).n
        (Fintype.card (chart x tag).selected.Residual) (charge x * coeff x tag) (det x tag) := by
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
  have hactivity (x : TorusFirstTreesInput T J) : activity x = part x false + part x true := by
    unfold activity part A
    rw [Fintype.sum_bool, mul_add, add_comm]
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
    rw [he, show charge (.inl P) = 1 from rfl, one_mul, show det (.inl P) false = 1 from hord _]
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
    rw [hpart, show charge (.inl P) = 1 from rfl, one_mul]
    let bad := Fintype.card (fat P).selected.Residual
    change vacuumTorusReservedEndpointCost σ η M (fat P).n bad _ _ ≤ _
    rw [he]
    exact vacuumTorusReservedEndpointCost_fat_le hη (norm_nonneg _) hcoef (hfat P hn).2 (hfat P hn).1
      (by
        change σ + η + 2 * (F.slice β).epsilon β + δ*(1+Real.log A) ≤ p/2
        unfold η
        linarith only [hσp,heps,hδlog,hp])
  have hfree (e : {e // e ∈ J}) : activity (.inr e) ≤ ENNReal.ofReal aCap := by
    rw [hactivity]
    have hz : part (.inr e) true = 0 := by simp [part, coeff, vacuumTorusEndpointSplitMass]
    rw [hz,add_zero,hpart]
    have he : (chart (.inr e) false).n = 1 := by
      rw [(chart (.inr e) false).size_eq]
      simp [torusFirstTreesInputPattern, torusFirstTreesFreeSourcePattern]
    let bad := Fintype.card (chart (.inr e) false).selected.Residual
    have hb : bad ≤ 1 :=
      (Fintype.card_subtype_le _).trans_eq ((Fintype.card_fin _).trans he)
    apply ENNReal.ofReal_le_ofReal
    change Real.exp (σ * ((chart (.inr e) false).n : ℝ)) *
      (charge (.inr e) * coeff (.inr e) false / det (.inr e) false *
        (Real.exp (η * ((chart (.inr e) false).n : ℝ)) * A^bad)) ≤ aCap
    rw [he, show charge (.inr e) = a from rfl, show det (.inr e) false = 1 from hord _, div_one]
    rw [Nat.cast_one, show coeff (.inr e) false = ‖rgBerezinEdgeCoefficient T w y e.val‖ from rfl]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (rgBerezinEdgeCoefficient_norm_le_one w y hy T e.val) ha.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hb) (Real.exp_nonneg _)) (by positivity)
      (by positivity)) (Real.exp_nonneg _)).trans ?_
    refine le_of_eq ?_ |>.trans haK
    unfold K
    simp only [mul_one, pow_one, Real.exp_add]
    ring
  exact ⟨hdet,hroot ξ hξ Q hT ((le_max_right _ _).trans hN) thin fatMass activity hthin hzero hfatMass
    (fun P => le_of_eq (hactivity (.inl P))) hfree⟩

end TiltedIsing.Impl.RG.Packet3

