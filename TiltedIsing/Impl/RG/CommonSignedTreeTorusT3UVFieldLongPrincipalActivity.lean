-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPressure
import Mathlib.Tactic

/-! # Temperature decay of the rooted principal patch activity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped ENNReal Topology Classical

/-- The empty-source pressure charts retain both temperature rates for
the actual unary BBF patch activity, including the support-tree weight. -/
theorem uvUnaryTorusPatchActivity_rooted_decay_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p η M σ : ℝ} (hp : 0 < p) (hη : 0 < η) (hηp : η ≤ p/16)
    (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hσp : σ ≤ p/4) :
    ∃ Kthin Kfat : ℝ, 0 < Kthin ∧ 0 < Kfat ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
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
  obtain ⟨Kfat,hKf,hfatBound⟩ :=
    torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope F (p/2) v
      (by positivity) hv.le (by dsimp [v]; linarith)
  have heps := (tendsto_order.1 F.epsilon_tendsto_zero).2 (p/32) (by positivity)
  have hpacks := coefficientRgTorusFatCharts_uniform_of_externalInputs F hexistence hparity δ hδ
  refine ⟨Kthin,Kfat,hKt,hKf,?_⟩
  filter_upwards [heps,hpacks,hthinBound,hfatBound] with β heps hpacks hthinBound hfatBound
  intro D hβ
  obtain ⟨N₁,hpacks⟩ := hpacks hβ
  obtain ⟨N₂,hfatAt⟩ := hfatBound hβ
  refine ⟨max N₁ N₂,?_⟩
  intro ξ hξ Q T hT hN w hw
  let J : Finset (RGTorusEdgeOrbit T) := ∅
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
  have hf := hfatAt ξ hξ Q T hT ((le_max_right _ _).trans hN) fatMass hzero hfatMass z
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

end TiltedIsing.Impl.RG.Packet3
