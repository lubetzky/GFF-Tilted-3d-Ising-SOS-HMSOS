-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlanePairing
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsLocalization
import Mathlib.Topology.Algebra.InfiniteSum.Real
import all TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.JetKernelMomentumRepresentative

/-! # Transport of the singleton Fourier readout to the field pin -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference

/-- A fixed-source Fourier sum is the field-pinned sum when the
total physical transfer is reciprocal. Moving the pin combines the
Fermi, quasiparticle and source characters at the same translation. -/
theorem packet9RouteB_singletonAnchored_hasSum_of_origin
    {p₀ : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p₀ U)
    {f : ℕ} (hf : 2 ≤ f) (col : Fin 3) (α : Fin f → Fin 4)
    (p : Fin f → ℝ × ℝ) (η : ℝ × ℝ)
    (hη : InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta p₀ α p l) + η))
    {v : ℂ}
    (hSum : HasSum (fun y : (Fin f → JetMultiIndex) × (Fin f → Pt) =>
      U [(0,col)] f (fun l => (α l,y.1 l)) y.2 *
        (jetSymbolPhase α p y.2 * jetWordMultiplier α y.1 p)) v) :
    let s := nativeUVC3LatticeSlots f 1 hf
    HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+1-1) =>
      let x := y.2.val ∘ s.symm
      let e : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr 0)), col)
      U [e] f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
        o4WardSamplingPhase η (rgIntegerDisplacement (x (.inr 0)))) v := by
  intro s
  let E₀ := oneSourceFieldAnchorEquiv f hf
  let E := (Equiv.refl (Fin f → JetMultiIndex)).prodCongr E₀
  apply (E.hasSum_iff).mp
  refine hSum.congr_fun fun y => ?_
  let t := -y.2 ⟨0, by omega⟩
  let x := (E₀ y.2).val ∘ s.symm
  let a (l : Fin f) : JetLeg := (α l,y.1 l)
  have hField : x ∘ Sum.inl = fun l => y.2 l + t := by
    funext l
    simp [x, E₀, oneSourceFieldAnchorEquiv, s, t, sub_eq_add_neg]
  have hSource : x (.inr 0) = t := by
    simp [x, E₀, oneSourceFieldAnchorEquiv, s, t]
  have hEdge : (selectedPatchFourierCoord (x (.inr 0)), col) =
      physicalT2ShiftEdge t (0,col) := by
    simp [hSource, physicalT2ShiftEdge]
  have hChar : renormalizedLatticeCharacter (jetWordMomentum p₀ a + jetQuasiMomentum α p + η) t = 1 := by
    apply renormalizedLatticeCharacter_eq_one_of_reciprocal
    rwa [jetPhysicalMomentum_sum] at hη
  have hPhase : o4WardSamplingPhase η (rgIntegerDisplacement t) = renormalizedLatticeCharacter η t := rfl
  symm
  change U [(0,col)] f a y.2 * (jetSymbolPhase α p y.2 * jetWordMultiplier α y.1 p) =
    U [(selectedPatchFourierCoord (x (.inr 0)), col)] f a (x ∘ Sum.inl) *
      (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
        o4WardSamplingPhase η (rgIntegerDisplacement (x (.inr 0)))
  rw [hEdge, hField, hSource, hPhase, jetSymbolPhase_translate,
    show U [physicalT2ShiftEdge t (0,col)] f a (fun k => y.2 k+t) =
      U [(0,col)] f a y.2 * renormalizedLatticeCharacter (jetWordMomentum p₀ a) t
      from hU t [(0,col)] f a y.2]
  rw [jetLatticeCharacter_momentum_add, jetLatticeCharacter_momentum_add] at hChar
  calc
    _ = (U [(0,col)] f a y.2 * (jetSymbolPhase α p y.2 * jetWordMultiplier α y.1 p)) *
        ((renormalizedLatticeCharacter (jetWordMomentum p₀ a) t *
          renormalizedLatticeCharacter (jetQuasiMomentum α p) t) *
          renormalizedLatticeCharacter η t) := by rw [hChar, mul_one]
    _ = _ := by ring

/-- Absolute position summability of the origin bilinear makes its
standard symbol the sum in the field-pinned coordinates. -/
theorem packet9RouteB_singletonAnchored_hasSum_symbol_of_abs
    {p₀ : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p₀ U)
    (col : Fin 3) (α : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) (η : ℝ × ℝ)
    (hη : InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta p₀ α p l) + η))
    (hMass : ∀ δ : Fin 2 → JetMultiIndex,
      Summable (fun x => ‖bilinear (0,col) (U [(0,col)]) α δ x‖)) :
    let s := nativeUVC3LatticeSlots 2 1 (by decide)
    HasSum (fun y : (Fin 2 → JetMultiIndex) × RGAnchoredPositionTuple 2 =>
      let x := y.2.val ∘ s.symm
      let e : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr 0)), col)
      U [e] 2 (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
        o4WardSamplingPhase η (rgIntegerDisplacement (x (.inr 0))))
      (sourceBilinearSymbol α (bilinear (0,col) (U [(0,col)]) α) p) := by
  apply packet9RouteB_singletonAnchored_hasSum_of_origin U hU (by decide) col α p η hη
  let K := bilinear (0,col) (U [(0,col)]) α
  let F (y : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt)) :=
    K y.1 y.2 * (jetSymbolPhase α p y.2 * jetWordMultiplier α y.1 p)
  have hK (δ x) : K δ x = U [(0,col)] 2 (fun l => (α l,δ l)) x := by
    have h0 : anchor ((0,col) : CoefficientRgEdge) = 0 := item5SourceAt_anchor 0 col
    simp [K, bilinear, h0]
  have hPhase (x : Fin 2 → Pt) : ‖jetSymbolPhase α p x‖ = 1 := by
    simp [jetSymbolPhase, Complex.norm_exp, Complex.mul_re]
  have hAbs (δ : Fin 2 → JetMultiIndex) : Summable (fun x => ‖F (δ,x)‖) := by
    simp only [F, norm_mul, hPhase, one_mul]
    exact (hMass δ).mul_right _
  have hSum : Summable F :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hAbs, Summable.of_finite⟩).of_norm
  have hInner (δ : Fin 2 → JetMultiIndex) : Summable (fun x => K δ x * jetSymbolPhase α p x) := by
    apply Summable.of_norm
    simpa only [norm_mul, hPhase, mul_one] using hMass δ
  have hRead := hSum.hasSum.prod_fiberwise fun δ =>
    ((hInner δ).hasSum.mul_right (jetWordMultiplier α δ p)).congr_fun
      (fun x => by simp only [F, mul_assoc])
  have hValue := hRead.unique (hasSum_fintype fun δ =>
    (∑' x, K δ x * jetSymbolPhase α p x) * jetWordMultiplier α δ p)
  change HasSum _ (∑ δ, (∑' x, K δ x * jetSymbolPhase α p x) * jetWordMultiplier α δ p)
  exact (hSum.hasSum_iff.mpr hValue).congr_fun (fun y => by simp only [F, hK])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
