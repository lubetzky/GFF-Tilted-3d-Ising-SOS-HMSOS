-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredAtomWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowRunningContactMass

/-! # Auxiliary local budgets at the reserved degree weight -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The restored contact block at any positive fixed degree weight has
the limiting plane mass. The pretrim comparison is used at its working
degree weight to obtain signed convergence of each contact amplitude. -/
theorem auxiliaryRestoredContactMass_tendsto_of_pretrimLimit
    {ι I : Type*} (l : Filter ι) (f : I → ℕ) (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (colors : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (T : ι → ℝ) (hT : ∀ x, 0 < T x) (R κ κ' ρ ρplus : ℝ)
    (hR : 0 < R) (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ)
    (ζ : ℂ) (hζ : ζ ≠ 0) (U : ι → ∀ i, VM (f i) 0) (V : ∀ i, VM (f i) 0)
    (kinetic : NativePositionLocalLabel 0 → ℂ) :
    let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
    let P := nativeJetPlaneFamilyMass f κ' a R R dirs V
    let mass (x : ι) :=
      letI : Fact (0 < R*T x) := ⟨mul_pos hR (hT x)⟩
      nativeJetFamilyMass f (T x) κ a R R dirs
    let labels := nativePositionLocalWordLabels
    let amp (G : NativePositionTrimGeometry) (Y : ∀ i, VM (f i) 0) (p : NativePositionLocalLabel 0) :=
      (∑' i, nativePositionContactAmplitude (trim i) G (colors i) ζ (Y i) p) - kinetic p
    Tendsto T l atTop → Tendsto (fun x => mass x (U x-V)) l (𝓝 0) → P < ⊤ →
    Tendsto (fun x =>
      letI : Fact (0 < T x) := ⟨hT x⟩
      letI : Fact (0 < R*T x) := ⟨mul_pos hR (hT x)⟩
      letI : Fact (0 < (R/2)*T x) := ⟨mul_pos (half_pos hR) (hT x)⟩
      nativeJetFamilyMass (m := 0) (labels.degree 0) (T x) κ ρplus (R/2) (R/2) (labels.directions 0)
        (fun p => VectorMeasure.dirac 0 (amp (nativePositionTrimGeometryT (T x) R hR) (U x) p)))
      l (𝓝 (nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ' ρplus (R/2) (R/2) (labels.directions 0)
        (fun p => VectorMeasure.dirac 0 (amp nativePositionTrimGeometryP V p)))) := by
  intro a P mass labels amp hPeriod hDiff hPlane
  obtain ⟨C,hC,hBound⟩ := ordinaryRestoredContactAtoms_windingMass_le_of_pretrim κ κ' hκ hκ'
  let tor (x : ι) :=
    letI : Fact (0 < T x) := ⟨hT x⟩
    letI : Fact (0 < R*T x) := ⟨mul_pos hR (hT x)⟩
    amp (nativePositionTrimGeometryT (T x) R hR) (U x)
  let plane := amp nativePositionTrimGeometryP V
  let atom (F : NativePositionLocalLabel 0 → ℂ) : ∀ m, NativePositionLocalLabel m → ℂ :=
    Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ) F (fun _ _ => 0)
  have hWind : Tendsto (fun x => ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T x))))
      l (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp (hPeriod.const_mul_atTop hR)).const_mul_atTop (sub_pos.mpr hκ'))
    simpa only [Function.comp_def, neg_mul, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  let price x := C*(mass x (U x-V) +
    ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T x)))*P)
  have hPrice : Tendsto price l (𝓝 0) := by
    simpa only [price, zero_mul, add_zero, mul_zero] using ENNReal.Tendsto.const_mul
      (hDiff.add (ENNReal.Tendsto.mul_const hWind (Or.inr hPlane.ne))) (Or.inr hC.ne)
  have hAtoms (p : NativePositionLocalLabel 0) : Tendsto (fun x => tor x p) l (𝓝 (plane p)) := by
    let c := ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (labels.directions 0 p))
    have hc : 0 < c := by
      apply ENNReal.ofReal_pos.mpr
      unfold nativeJetContactWeight
      positivity
    have hInv := ENNReal.inv_ne_top.mpr hc.ne'
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    have hUpper := ENNReal.Tendsto.const_mul (a := c⁻¹) hPrice (Or.inr hInv)
    rw [mul_zero] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [(tendsto_order.mp hDiff).2 ⊤ ENNReal.zero_lt_top] with x hx
    let : Fact (0 < T x) := ⟨hT x⟩
    let : Fact (0 < R*T x) := ⟨mul_pos hR (hT x)⟩
    let : Fact (0 < (R/2)*T x) := ⟨mul_pos (half_pos hR) (hT x)⟩
    have hPlaneTorus : mass x V ≤ P := by
      unfold mass P nativeJetFamilyMass nativeJetPlaneFamilyMass
      refine ENNReal.tsum_le_tsum fun i => ?_
      let : Nonempty (Slots (f i) 0) := ⟨.inl ⟨0,hp i⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun y =>
        (referencePlanar_torusSteinerWeight_le_planar (R*T x) κ hκ.le (R • y)).trans
          (referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le (R • y)))
    have hTor : mass x (U x) < ⊤ := by
      refine (le_trans ?_ (add_le_add le_rfl hPlaneTorus)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hx,hPlane⟩)
      have h := nativeJetFamilyMass_sub_le f (T x) κ a R R dirs (U x) V 0
      simp only [Pi.zero_apply, sub_zero] at h
      exact h
    have h := hBound f hf hp colors dirs trim (T x) R ρ hR hρ ζ hζ (U x) V kinetic hTor hx hPlane
    change nativeJetFamilyMass (m := 0) (labels.degree 0) (T x) κ ρ (R/2) (R/2) (labels.directions 0)
      (nativePositionContactAtoms labels (atom (tor x)) 0 -
        nativePositionContactAtoms labels (atom plane) 0) ≤ price x at h
    rw [nativePositionContactAtoms_torus_differenceMass_eq] at h
    have hTerm : c * ‖tor x p-plane p‖ₑ ≤ price x := by
      have hOne := ENNReal.le_tsum (f := fun l : NativePositionLocalLabel 0 =>
        ENNReal.ofReal (nativeJetContactWeight (0 : Fin 2).val ρ (R/2) (labels.directions 0 l)) *
          ‖atom (tor x) 0 l - atom plane 0 l‖ₑ) p
      simpa only [c, atom, Fin.cases_zero, Fin.val_zero] using hOne.trans h
    have hMul := mul_le_mul' (le_refl c⁻¹) hTerm
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' ENNReal.ofReal_ne_top, one_mul] at hMul
  have h := nativePositionContactAtoms_torus_mass_tendsto_of_signedAmplitudes
    l labels 0 T κ ρplus (R/2) (fun x => mul_pos (half_pos hR) (hT x)) (atom ∘ tor)
    (fun _ => atom (fun _ => 0)) plane (fun p => by
      simpa only [Function.comp_apply, atom, Fin.cases_zero, sub_zero] using hAtoms p)
  have hPlaneMass : nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ' ρplus
      (R/2) (R/2) (labels.directions 0) (fun p => VectorMeasure.dirac 0 (plane p)) =
      ∑ p, ENNReal.ofReal (nativeJetContactWeight 0 ρplus (R/2) (labels.directions 0 p)) *
        ‖plane p‖ₑ := by
    change nativeJetPlaneFamilyMass (labels.degree 0) κ' ρplus (R/2) (R/2) (labels.directions 0)
      (nativePositionContactAtoms labels (atom plane) 0) = _
    exact nativePositionContactAtoms_plane_mass_eq labels (atom plane) 0 κ' ρplus (R/2)
  change Tendsto _ l (𝓝 (nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ' ρplus
    (R/2) (R/2) (labels.directions 0) (fun p => VectorMeasure.dirac 0 (plane p))))
  rw [hPlaneMass]
  refine h.congr fun x => ?_
  let : Fact (0 < (R/2)*T x) := ⟨mul_pos (half_pos hR) (hT x)⟩
  change nativeJetFamilyMass (labels.degree 0) (T x) κ ρplus (R/2) (R/2) (labels.directions 0)
    (nativePositionContactAtoms labels (atom (tor x)) 0 - nativePositionContactAtoms labels
      (atom (fun _ => 0)) 0) = _
  have hEq : nativePositionContactAtoms labels (atom (tor x)) 0 -
      nativePositionContactAtoms labels (atom (fun _ => 0)) 0 =
      fun p => VectorMeasure.dirac 0 (tor x p) := by
    funext p
    rw [Pi.sub_apply]
    change VectorMeasure.dirac 0 (tor x p) - VectorMeasure.dirac 0 0 = _
    rw [VectorMeasure.dirac_zero, sub_zero]
  rw [hEq]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
