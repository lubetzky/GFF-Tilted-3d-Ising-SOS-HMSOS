-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticRowRead
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import Mathlib.Tactic

/-! # Diagonal quadratic mesh tests of ordinary torus rows -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The mass and two slope tests on the four adapted mesh modes. The
chirality of the two tested fields is the same. -/
@[expose] noncomputable def nativePositionQuadraticMeshRead
    (c L : ℝ) (w : ℤˣ) (axis : Option (Fin 2)) : Alg (irDim c L) →ₗ[ℂ] ℂ :=
  let p := fun n => nativeSourceProbe c L n w w
  match axis with
  | none => (1/4 : ℂ) • (p (0,0) + p (-1,0) + p (0,-1) + p (-1,-1))
  | some i =>
    ((L : ℂ) / (4 * Real.pi)) •
      (if i = 0 then p (0,0) - p (-1,0) + p (0,-1) - p (-1,-1)
       else p (0,0) - p (0,-1) + p (-1,0) - p (-1,-1))

/-- In unabsorbed field units the quadratic mesh reads the finite
ordinary local values. -/
theorem nativePositionQuadraticMeshRead_eq_finiteLocalValues
    (c L : ℝ) (w : ℤˣ) (axis : Option (Fin 2)) (V : Alg (irDim c L)) :
    nativePositionQuadraticMeshRead c L w axis V =
      match axis with
      | none => (finiteLocalValues c L V).nu w
      | some i => if i = 0 then ((finiteLocalValues c L V).grad w).1
                  else ((finiteLocalValues c L V).grad w).2 := by
  cases axis with
  | none =>
    simp only [nativePositionQuadraticMeshRead, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, nativeSourceProbe_eq_twoPointKernel, finiteLocalValues]
    ring
  | some i =>
    fin_cases i <;> simp [nativePositionQuadraticMeshRead, finiteLocalValues,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      smul_eq_mul, nativeSourceProbe_eq_twoPointKernel]

private theorem sourceProbe_of_maskedPairCoords (c L T : ℝ) (j : ℕ)
    (n : ℤ × ℤ) (w : ℤˣ) (hn : n ∈ irModes c L)
    (hp : irEquiv c L (⟨n, hn⟩, w) ∈ lowShellModes c L j)
    {ι : Type*} (s : Finset ι) (X : ι → Alg (irDim c L)) (Y : Alg (irDim c L)) (k : ℂ)
    (h : ∀ u : Finset (Fin (4*irDim c L)), u.card = 2 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z) →
      ∑ i ∈ s, (basis _).coord u (X i) = k * (basis _).coord u Y) :
    ∑ i ∈ s, nativeSourceProbe c L n w w (X i) = k * nativeSourceProbe c L n w w Y := by
  classical
  let p := irEquiv c L (⟨n, hn⟩, w)
  let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
  have hne : phiIdx p true ≠ phiIdx p false := by
    intro hEq
    have := congrArg Fin.val hEq
    simp [phiIdx] at this
  have hu : ∀ i ∈ u, blockMode i ∈ lowShellModes c L j := by
    simp only [u, Finset.mem_insert, Finset.mem_singleton]
    rintro i (rfl | rfl) <;> simpa only [blockMode_phi] using hp
  have hMask (Z : Alg (irDim c L)) :
      (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z := by
    rw [nativeReceivingLowModeProjection_eq]
    simp only [Module.Basis.coord_apply, repr_torus]
    rw [Finset.prod_eq_one (fun i hi => ite_eq_left (hu i hi)), one_mul]
  have hProbe : nativeSourceProbe c L n w w =
      ((L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1)) • (basis _).coord u := by
    simp only [nativeSourceProbe, dite_eq_left hn]
    rfl
  rw [hProbe]
  simp only [LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    h u (Finset.card_pair hne) (nativeCenteredRetainedTranslation_phiPair_neutral c L T p) hMask]
  ring

/-- A signed identity on the neutral degree-two coordinates of the receiving
mask can be tested by any diagonal mass or slope mesh. -/
theorem nativePositionQuadraticMeshRead_of_maskedPairCoords (c L T : ℝ) (j : ℕ)
    (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,w) ∈ lowShellModes c L j)
    {ι : Type*} (s : Finset ι) (X : ι → Alg (irDim c L)) (Y : Alg (irDim c L)) (k : ℂ)
    (h : ∀ u : Finset (Fin (4*irDim c L)), u.card = 2 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z) →
      ∑ i ∈ s, (basis _).coord u (X i) = k * (basis _).coord u Y) :
    ∑ i ∈ s, nativePositionQuadraticMeshRead c L w axis (X i) =
      k * nativePositionQuadraticMeshRead c L w axis Y := by
  have hProbe (n : ℤ × ℤ) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ∑ i ∈ s, nativeSourceProbe c L n w w (X i) = k * nativeSourceProbe c L n w w Y := by
    obtain ⟨hn, hp⟩ := hMode n hn
    exact sourceProbe_of_maskedPairCoords c L T j n w hn hp s X Y k h
  have h00 := hProbe (0,0) (by simp)
  have h01 := hProbe (0,-1) (by simp)
  have h10 := hProbe (-1,0) (by simp)
  have h11 := hProbe (-1,-1) (by simp)
  rcases axis with _ | axis
  · simp only [nativePositionQuadraticMeshRead, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.add_apply, ← Finset.mul_sum, Finset.sum_add_distrib, h00, h01, h10, h11]
    ring
  · fin_cases axis <;>
      simp [nativePositionQuadraticMeshRead, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.add_apply, LinearMap.sub_apply, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, h00, h01, h10, h11] <;> ring

/-- Before a period limit, each quadratic mesh reads the signed Taylor
branches and contact atoms of one ordinary row at outgoing divisor one. -/
theorem NativePositionTrim.quadraticMesh_T {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (0 : Fin 2).val dirs) (c L T r κ : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (j : ℕ) (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,w) ∈ lowShellModes c L j)
    (a : ℂ) (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤)
    (hRows : ∀ b, IsFiniteMeasure
      (trim.measure (nativePositionTrimGeometryT T r hr) U b).variation) :
    let Q := nativeReceivingLowModeProjection c L j
    let K := nativePositionQuadraticMeshRead c L w axis
    K (Q (nativeSuccessorPairedJetWord c L T a β dirs U)) =
      (∑ b, K (Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (trim.measure (nativePositionTrimGeometryT T r hr) U b)))) +
      nativePositionContactAtomRead trim c L T a (nativePositionTrimGeometryT T r hr) β 1 K U := by
  classical
  intro Q K
  let σ := nativePositionTrimGeometryT T r hr
  let X : trim.Branch ⊕ NativePositionLocalLabel 0 → Alg (irDim c L) :=
    Sum.elim (fun b => Q (nativeSuccessorPairedJetWord c L T a β (trim.directions b)
        (trim.measure σ U b)))
      (fun l => nativeSuccessorPairedJetWord c L T a
        (nativePositionLocalWordLabels.colors 0 l) (nativePositionLocalWordLabels.directions 0 l)
        (VectorMeasure.dirac
          (0 : (Fin (nativePositionLocalWordLabels.degree 0 l) ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ)
          (nativePositionContactAmplitude trim σ β 1 U l)))
  have H := nativePositionQuadraticMeshRead_of_maskedPairCoords c L T j w axis hMode Finset.univ X
    (Q (nativeSuccessorPairedJetWord c L T a β dirs U)) 1 (fun u _ hN hMask => by
      rw [Fintype.sum_sum_type]
      simp only [X, Sum.elim_inl, Sum.elim_inr, one_mul]
      have hBranches := trim.maskedCoord_T c L T r κ hr hκ j a β u hN U hU hRows hMask
      have hAtoms := nativePositionContactAtomRead_eq_contactReadT (m := 0) trim c L T r hr a u hN
        β 1 U
      unfold nativePositionContactAtomRead at hAtoms
      simp only [inv_one, one_pow, one_mul] at hAtoms
      rw [hBranches, hAtoms]
      ring)
  rw [Fintype.sum_sum_type] at H
  simp only [X, Sum.elim_inl, Sum.elim_inr, one_mul] at H
  unfold nativePositionContactAtomRead
  exact H.symm

end TiltedIsing.Impl.Reference.Packet7R1
