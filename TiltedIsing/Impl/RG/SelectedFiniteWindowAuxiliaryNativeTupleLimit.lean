-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeCompensatedMeasure
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPhysicalCutoffKinetic
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPhysicalCutoffKinetic
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass

/-! # The common auxiliary and native compensated tuple limit -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The auxiliary period followed by physical exhaustion gives the same
signed tuple value as the auxiliary reader on the native plane seed
and the two native finite-period kinetic subtraction words. -/
theorem selectedAuxiliaryCompensatedWindow_periodFirst_eq_nativeInputLimit_of_seedCutoffLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
    (z : ℂ) (hz : ‖z‖ < 1/4) (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord)
    (U V : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
    let S := {L : ℝ // max 1 t⁻¹ ≤ L}
    let l := (atTop : Filter S).curry (atTop : Filter ℕ)
    let w (x : S × ℕ) : Window :=
      ⟨D,x.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans x.1.property),x.2⟩
    let Z (x : S × ℕ) := zAt (w x) g 0
    let Side := {B : ℝ // 0 < B}
    let m : Filter Side := comap Subtype.val atTop
    let β k := auxiliaryCompensatedColors (p k)
    let native (B : Side) k :=
      cast (congrArg (fun f => VM f 0)
        (nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv (p k)))
        (nativeCenteredZeroMeasure z ((g : ℂ)/(Q.discriminant : ℂ)) U
          (nativeCenteredC3KineticCoefficient Q t (t*B.val) 0 z a)
          (auxiliaryCompensatedWordNativeEquiv (p k)))
    (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D) f hf β
      (U f hf β) (V f hf β)) →
    Tendsto Z l (𝓝 z) →
    ∃ A : S × ℕ → ℂ, ∃ v : ℂ,
      (∀ᶠ x in l, Tendsto (fun B : Side =>
        selectedAuxiliaryBareWordKineticRead D B (Z x) β
          (fun k => auxiliaryCompensatedMeasure (w x) g (t*B.val) (Z x) (p k))) m (𝓝 (A x))) ∧
      Tendsto A l (𝓝 v) ∧
      Tendsto (fun B => selectedAuxiliaryBareWordKineticRead D B z β (native B)) m (𝓝 v) := by
  classical
  intro D c t Q a S l w Z Side m β native hNative hZ
  let : Nonempty S := ⟨⟨_,le_rfl⟩⟩
  have : IsDirectedOrder S := ⟨fun x y =>
    ⟨⟨max x.val y.val,x.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  let : l.NeBot := by
    apply Filter.neBot_iff.2
    intro he
    have hh : ∀ᶠ _ : S × ℕ in l, False := by rw [he]; simp
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  let μ (x : S × ℕ) (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (lift (w x) (n+1) Fin.elim0 α (o k)).plane
  choose ν hFin hLim using fun (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) =>
    finiteWindow_ordinaryLift_quadraticVariation_tendsto D (n+1) (2*(k+1))
      (Nat.succ_pos _) (by omega) (even_two_mul _) α
  let seed (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    ((2*(k+1) : ℕ) : ℂ)⁻¹ • ∑ j, (ν k n α j).map (referenceUV_reanchor (o k))
  let X (x : S × ℕ) (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (μ x k n α).map (fun y => t • y)
  let Y (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :=
    (seed k n α).map (fun y => t • y)
  have ht := packet7InitialRadius_half_pos D
  have ht₁ : t ≤ 1 := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  have hX (x : S × ℕ) k n α κ :
      (∫⁻ y, referencePlanar_steinerWeight κ y ∂(X x k n α).variation) < ⊤ := by
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) (measurable_const_smul _)]
    exact finiteWindowLift_planarSteinerMass_lt_top (w x) (n+1)
      ((le_max_left _ _).trans x.1.property) (even_two_mul _) κ t Fin.elim0 α (o k)
  have hY k n α : (∫⁻ y, referencePlanar_steinerWeight 0 y ∂(Y k n α).variation) < ⊤ := by
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable 0) (measurable_const_smul _)]
    exact (lintegral_mono fun y =>
      referencePlanar_p115_steinerWeight_smul_le _ 0 ht.le ht₁ le_rfl y).trans_lt (hLim k n α (o k)).1
  have hWeight (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) : Tendsto (fun x =>
      ∫⁻ y, referencePlanar_steinerWeight 0 y ∂(X x k n α - Y k n α).variation) l (𝓝 0) := by
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    exact map_weightedVariation_tendsto_of_contraction (fun x => μ x k n α) (seed k n α)
      t ht.le ht₁ (hLim k n α (o k)).2
  have hTV (k n : ℕ) (α : Fin (2*(k+1)) → Bool × Bool) :
      Tendsto (fun x => VectorMeasure.etvDist (μ x k n α) (seed k n α)) l (𝓝 0) := by
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLim k n α (o k)).2 (fun _ => zero_le) (fun x => ?_)
    rw [VectorMeasure.etvDist, ← lintegral_one]
    exact lintegral_mono (referencePlanar_steinerWeight_one_le 0 le_rfl)
  obtain ⟨A,v,hAux,hInput,hA⟩ := selectedAuxiliaryCompensatedTuple_periodFirst_tendsto P i g l
    Z z hz hZ X Y (Eventually.of_forall hX) hY hWeight r p
  refine ⟨A,v,hAux.mono (fun x hx => hx.congr fun B => by congr 1),hA,?_⟩
  refine hInput.congr fun B => ?_
  congr 1
  funext k
  exact (auxiliaryCompensatedLimitMeasure_eq_native_of_seedCutoffLimits
    D g z seed U V hTV hNative (t*B.val) (p k)).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
