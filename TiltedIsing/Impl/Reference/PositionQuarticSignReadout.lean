-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactAtomReadout
public import TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
public import TiltedIsing.Impl.Reference.SquareChartQuarticContact
import all TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
public import TiltedIsing.Impl.Reference.NativeField
import Mathlib.Tactic

/-! # Orientation of the quartic contact in the native mesh readout -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The position-space ordered contact and the common-mode Fourier
extractor use the same exterior sign. Their ordered words differ
by exchanging the two fields of each chirality. -/
theorem packet7C3QuarticLabelSign_eq_nativePositionQuarticContactSign
    (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (β : Fin 4 → Bool × Bool) :
    packet7C3QuarticLabelSign c L n hn β =
      nativePositionQuarticContactSign β nativePositionLocalQuarticColors := by
  classical
  have hPerm (γ : Fin 4 → Bool × Bool) (π : Equiv.Perm (Fin 4)) :
      packet7C3QuarticLabelSign c L n hn (γ ∘ π) =
        ((π.sign : ℤ) : ℂ) * packet7C3QuarticLabelSign c L n hn γ := by
    unfold packet7C3QuarticLabelSign
    rw [← Function.comp_assoc, (ExteriorAlgebra.ιMulti ℂ 4 (M := Gen (irDim c L))).map_perm]
    simp only [Units.smul_def]
    rw [map_zsmul, zsmul_eq_mul]
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hτ : nativePositionLocalQuarticColors = quarticOrderedLabels ∘ τ := by
    funext k
    fin_cases k <;> rfl
  have hCanonical : packet7C3QuarticLabelSign c L n hn nativePositionLocalQuarticColors = 1 := by
    rw [hτ, hPerm, quarticLabelSign_ordered]
    norm_num [τ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  rw [nativePositionQuarticContactSign_canonical]
  by_cases hβ : Function.Injective β
  · let e := Equiv.ofBijective β
      ((Fintype.bijective_iff_injective_and_card β).mpr ⟨hβ, by decide⟩)
    let π : Equiv.Perm (Fin 4) := e.trans nativePositionLocalQuarticEquiv.symm
    have hπ : β = nativePositionLocalQuarticColors ∘ π := by
      funext k
      exact (nativePositionLocalQuarticEquiv.apply_symm_apply (e k)).symm
    rw [Fintype.sum_eq_single π (fun σ hσ => by
      apply ite_eq_right
      intro h
      exact hσ (Equiv.ext fun k => nativePositionLocalQuarticEquiv.injective
        (congrFun (h.symm.trans hπ) k))),
      ite_eq_left hπ]
    conv_lhs => rw [hπ, hPerm, hCanonical, mul_one]
  · have hZero : packet7C3QuarticLabelSign c L n hn β = 0 := by
      unfold packet7C3QuarticLabelSign
      rw [(ExteriorAlgebra.ιMulti ℂ 4).map_eq_zero_of_not_injective _ (fun h =>
        hβ (Function.Injective.of_comp h)), map_zero]
    rw [hZero]
    symm
    apply Finset.sum_eq_zero
    intro π _
    apply ite_eq_right
    intro h
    exact hβ (h ▸ nativePositionLocalQuarticEquiv.injective.comp π.injective)

/-- At degree four, the canonical contact uses the signed zeroth
moment on the coherent field pin. Derivative-labelled rows have zero
constant contact. -/
theorem nativePositionContactAmplitude_canonical_quartic
    {dirs : Fin 4 → List (Fin 2)} (tr : NativePositionTrim 4 0 dirs)
    (G : NativePositionTrimGeometry) (β : Fin 4 → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativePositionContactAmplitude (m := 0) tr G β ζ U (.inr nativePositionLocalQuarticColors) =
      if ordinaryJetOrder dirs = 0 then ζ⁻¹ ^ 2 *
        (nativePositionQuarticContactSign β nativePositionLocalQuarticColors *
          nativePositionTrimFirstContact G (.inl 0) U) else 0 := by
  classical
  have hDegree :
      (4 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inr nativePositionLocalQuarticColors) := rfl
  cases tr with
  | keep h =>
    have hOrder : ordinaryJetOrder dirs ≠ 0 := by omega
    simp only [nativePositionContactAmplitude, dite_eq_left hDegree,
      NativePositionTrim.contactAmplitudes, List.map_nil, List.sum_nil, mul_zero, ite_eq_right hOrder]
  | quadratic hf _ _ => omega
  | slope hf _ _ => omega
  | quartic _ _ h =>
    simp only [nativePositionContactAmplitude, dite_eq_left hDegree,
      show ¬ (4 : ℕ) = 2 by decide, dite_false, dite_true,
      NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Fin.cast_refl, Function.comp_id, h, ite_true]
    rfl
  | marked _ hm _ => omega

/-- The quartic mesh error applies to the contacts removed by the
position shell itself. The coherent lift and field pin in the mesh
test are those of the actual Taylor trim. -/
theorem nativePositionQuarticContact_labelledFamily_meshError
    {I : Type*} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes (packet7InitialRadius D) L)
    (hMode : ∀ w : ℤˣ, irEquiv (packet7InitialRadius D) L (⟨(0,0),h⟩,w) ∈
      lowShellModes (packet7InitialRadius D) L j)
    (β : I → Fin 4 → Bool × Bool) (ds : I → Fin 4 → List (Fin 2))
    (tr : ∀ i, NativePositionTrim 4 0 (ds i))
    (μ : I → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    let err i := packet7C3QuarticLogReadout c L (nativeReceivingLowModeProjection c L j
        (nativeSuccessorPairedJetWord c L T a (β i) (ds i) (μ i))) -
      (Q.sqrtDisc : ℂ)^2 * nativePositionContactAmplitude (m := 0) (tr i)
        (nativePositionTrimGeometryT T r hr) (β i) 1 (μ i) (.inr nativePositionLocalQuarticColors)
    let pre := nativeJetFamilyMass (fun _ : I => 4) T κ ρ (r/2) r ds μ
    pre < ⊤ → Summable (fun i => ‖err i‖) ∧
      ‖∑' i, err i‖ₑ ≤
        ENNReal.ofReal (Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
          2 * Real.pi) / (T*r*ρ^4))) * pre := by
  classical
  intro c T Q a err pre hpre
  let pin : Fin 4 ⊕ Fin 0 := .inl 0
  let u := (exists_nativeJet_scaledCoherentLift T r hr pin).choose
  have hu := (exists_nativeJet_scaledCoherentLift T r hr pin).choose_spec
  have hMesh := nativeSquareQuarticContact_labelledFamily_error D hL j κ ρ r hr hκ hρ
    hFine h hMode (fun _ => pin) β ds μ (fun _ => u) (fun _ => hu.1) (fun _ => hu.2.1)
    (fun _ => hu.2.2.1) (fun _ => hu.2.2.2) hpre
  let S := {x | referenceUV_liftSign (fun k =>
    referenceUV_liftImageIndex T (x k - x pin) (u x k)) = 1}
  have hContact (i : I) :
      (Q.sqrtDisc : ℂ)^2 * nativePositionContactAmplitude (m := 0) (tr i)
        (nativePositionTrimGeometryT T r hr) (β i) 1 (μ i) (.inr nativePositionLocalQuarticColors) =
      if ordinaryJetOrder (ds i) = 0 then
        (Q.sqrtDisc : ℂ)^2 * packet7C3QuarticLabelSign c L (0,0) h (β i) *
          ((μ i).restrict S - (μ i).restrict Sᶜ) Set.univ else 0 := by
    rw [nativePositionContactAmplitude_canonical_quartic,
      packet7C3QuarticLabelSign_eq_nativePositionQuarticContactSign]
    have hSigned : nativePositionTrimFirstContact (nativePositionTrimGeometryT T r hr) pin (μ i) =
        ((μ i).restrict S - (μ i).restrict Sᶜ) Set.univ := rfl
    change _ * (if _ then _ * (_ * nativePositionTrimFirstContact _ pin (μ i)) else _) = _
    rw [hSigned]
    by_cases hi : ordinaryJetOrder (ds i) = 0 <;>
      simp [hi, mul_assoc]
  simpa only [err, hContact] using hMesh

/-- When the undivided quartic mesh tends to the signed position
amplitude times the restored chart factor, the prescribed canonical
contact is that amplitude with exactly one outgoing field division. -/
theorem nativePositionPrescribedOrdinaryContacts_quartic_eq_of_raw_limit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (a : ℂ)
    (h : Tendsto (fun L : ℝ => (finiteLocalValues (packet7InitialRadius D) L
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g j L)).quartic) atTop
      (𝓝 ((packet7C3Parameters D).sqrtDisc ^ 2 * a))) :
    nativePositionPrescribedOrdinaryContacts D g j (.inr nativePositionLocalQuarticColors) =
      (nativeDivisor D g j)⁻¹ ^ 2 * a := by
  let Q := packet7C3Parameters D
  let ζ := nativeDivisor D g j
  let Δ : ℂ := Q.sqrtDisc
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne'
  have hQuartic : (limitLocalValues (packet7InitialRadius D)
      (gmt20NativePotential Q packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g j)).quartic =
      Δ^2 * a := h.limUnder_eq
  have hQ : packet7C3ComplexQuartic D j g = (Δ^2 * a) / ζ^2 := by
    unfold packet7C3ComplexQuartic gmt20NativeQuartic
    exact congrArg (fun x : ℂ => x / ζ^2) hQuartic
  simp only [nativePositionPrescribedOrdinaryContacts, ite_true, packet7C3NativeOrdinaryHistory, hQ]
  change (Δ^2 * a) / ζ^2 / Δ^2 = ζ⁻¹ ^ 2 * a
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow]
  calc
    _ = (Δ^2 * (Δ^2)⁻¹) * ((ζ^2)⁻¹ * a) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hΔ), one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
