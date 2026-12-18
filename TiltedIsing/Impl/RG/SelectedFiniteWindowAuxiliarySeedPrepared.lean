-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedHaarSupport
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPreparedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import TiltedIsing.Impl.RG.FiniteWindowGeometricSummability
import all TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.Reference.PositionWordSupport

/-! # Signed prepared input at auxiliary scale zero -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The signed auxiliary seed at each positive even coordinate is the
restored native word sum. This includes the nonneutral coordinates,
where both Haar projections vanish. -/
theorem finiteWindow_seedCoeff_eq_nativePairedWords
    (w : Window) (hL : 1 ≤ w.L) (B s : ℝ) (hB : 0 < B) (hs : 0 < s)
    (a : ℂ) (ha : a ≠ 0) (r : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty)
    (he : Even u.card) :
    let c := packet7InitialRadius w.D
    let T := s*B
    let : Fact (0 < T) := ⟨mul_pos hs hB⟩
    let o : Slots u.card 0 := .inl ⟨0,Finset.card_pos.mpr hu⟩
    let μ (β : Fin u.card → Bool × Bool) := (lift w r Fin.elim0 β o).plane
    let price (β : Fin u.card → Bool × Bool) :=
      ∏ i, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹)
    seedCoeff w B r u = ((s : ℂ)^2)⁻¹ * ∑ β, (price β)⁻¹ *
      nativeSuccessorPairedJetCoord c B T a u β (fun _ => []) ((μ β).map (fun x => s • x)) := by
  classical
  intro c T hT o μ price
  let : Fact (0 < T) := hT
  let : Nonempty (Slots u.card 0) := ⟨o⟩
  have hWeight (x : Pos u.card 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
    simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight,
      referenceUV_steinerWeight]
  have hFinite (β : Fin u.card → Bool × Bool) : IsFiniteMeasure (μ β).variation := by
    have h := finiteWindowLift_planarSteinerMass_lt_top w r hL he 0 0 Fin.elim0 β o
    simp only [hWeight, lintegral_one] at h
    exact ⟨h⟩
  by_cases hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T z l) = 1
  · exact finiteWindow_seedCoeff_eq_nativePairedWords_of_neutral w B s hB hs a ha r u hu hFinite hNeutral
  · push Not at hNeutral
    obtain ⟨z,hz⟩ := hNeutral
    have hSize : s • (s⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [finiteWindow_seedCoeff_eq_zero_of_nonneutral w B s hB hs r u hu he hFinite
      (s⁻¹ • z) (by simpa only [hSize] using hz)]
    symm
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro β _
    let : IsFiniteMeasure (μ β).variation := hFinite β
    have : IsFiniteMeasure ((μ β).map (fun x => s • x)).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    rw [nativeSuccessorPairedJetCoord_eq_zero_of_nonneutral c B T a u he β
      (fun _ => []) _ z hz, mul_zero]

/-- The compiled masked auxiliary input of the first absorbed shell is
the divided seed series plus a single compensated kinetic contribution. -/
theorem finiteWindow_ordinaryZero_preparedCoord_hasSum
    (w : Window) (hL : 1 ≤ w.L) :
    ∃ ρ > (0 : ℝ), ∀ (g B s : ℝ), |g| < ρ → ∀ (hB : 0 < B) (hs : 0 < s) (a : ℂ),
    a ≠ 0 → ∀ (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty),
    Even u.card →
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := s*B
    let : Fact (0 < T) := ⟨mul_pos hs hB⟩
    let o : Slots u.card 0 := .inl ⟨0,Finset.card_pos.mpr hu⟩
    let μ (r : ℕ) (β : Fin u.card → Bool × Bool) := (lift w r Fin.elim0 β o).plane
    let price (β : Fin u.card → Bool × Bool) :=
      ∏ i, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹)
    let read := (basis (irDim c B)).coord u
    let Q := nativeReceivingLowModeProjection c B 0
    let z := zAt w g 0
    let K := localQuadratic c B (fun _ => 0) (fun ω =>
      (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
    (∀ V, read (Q V) = read V) →
    HasSum (fun r : ℕ => (1+z)⁻¹ ^ (u.card/2) * ((g : ℂ)^r *
      (((s : ℂ)^2)⁻¹ * ∑ β, (price β)⁻¹ *
        nativeSuccessorPairedJetCoord c B T a u β (fun _ => []) ((μ r β).map (fun x => s • x))) -
      if r = 0 then read K else 0))
      (read (Q (gmt20NativeShellInput P c B z (ordinary w g 0 B)))) := by
  classical
  obtain ⟨ρ,hρ,H⟩ := nativeWindowSeedCoeff_summable_small_of_ordered_majorant w
  refine ⟨ρ,hρ,?_⟩
  intro g B s hg hB hs a ha u hu he c P T hT o μ price read Q z K hMask
  let : Fact (0 < T) := hT
  have hCoord : read (ordinary w g 0 B) = ∑' r, (g : ℂ)^r * seedCoeff w B r u := by
    change (basis (irDim (packet7InitialRadius w.D) B)).coord u (ordinary w g 0 B) = _
    simp [ordinary, seed, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hSeed : HasSum (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r u)
      (read (ordinary w g 0 B)) := hCoord ▸ (H B u g hg).hasSum
  have hK : HasSum (fun r : ℕ => if r = 0 then read K else 0) (read K) :=
    hasSum_ite_eq 0 _
  rw [hMask, gmt20NativeShellInput, coord_rescaleEven, map_sub]
  refine ((hSeed.sub hK).mul_left ((1+z)⁻¹ ^ (u.card/2))).congr_fun fun r => ?_
  rw [finiteWindow_seedCoeff_eq_nativePairedWords w hL B s hB hs a ha r u hu he]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
