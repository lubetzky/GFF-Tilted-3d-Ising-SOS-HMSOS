-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSignedSymbols
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSymbolSupport

/-! # The exact continuum integral of a signed normalized reference matching -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The continuum integrand before solving the tree momenta. Each
matched line uses its original shell and flavor. Each vertex uses
the complete ordered symbol, with its original mask
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
@[expose] noncomputable def coefficientRgReferenceRoutedSymbol
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (k : Fin q → ReferenceSamplingPlane) : ℂ :=
  let t := referenceWickAngularMomentum ∘ k
  let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
  let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
    (fun e => jetWhiteLabel (w e))) α
  let slot (v : Fin r) (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
  (∏ e, criticalComplexShells D z true j (w e) (t e)) *
    ∏ v, if mask v (b ∘ slot v) then
      (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0

/-- The signed normalized lattice matching is the integral over
the actual independent loop momenta when the external physical
momentum is zero. For nonzero reciprocal output it vanishes.
The inherited symbols need no degree-four restriction. The
determinant permutation sign, vertex normalization, masks and
retained plane-wave test are all the original ones
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceSignedWick_eq_exactSymbolIntegral
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (pin : (v : Fin r) → Fin (d v + 2))
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hu : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u) :
    let a := A.wickCenterCharges σ D.shell.p w α u
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let π := A.routedSlotsEquiv d hd
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let slot (v : Fin r) (i : Fin (d v + 2)) := π ⟨v, i⟩
    let black (e : Fin q) := Fin.castAdd n (Fin.castAdd q e)
    let white (e : Fin q) := Fin.castAdd n (Fin.natAdd q e)
    let retain (i : Fin n) := Fin.natAdd (q + q) i
    let X (v : Fin r) := (Fin (d v + 2) → JetMultiIndex) × JetAnchoredPositionTupleAt (d v + 1) (pin v)
    let x (i : (v : Fin r) → X v) (l : Fin (q + q + n)) := (i (π.symm l).1).2.val (π.symm l).2
    let m (i : (v : Fin r) → X v) (l : Fin (q + q + n)) := (i (π.symm l).1).1 (π.symm l).2
    let W (i : (v : Fin r) → X v) :=
      ∏ v, if mask v (b ∘ slot v) then
        (K v).value (d v + 2) (fun l => (b (slot v l), (i v).1 l)) (i v).2.val else 0
    let V (i : (v : Fin r) → X v) :=
      W i * (jetSymbolPhase α u (x i ∘ retain) * jetWordMultiplier α (m i ∘ retain) u)
    let ξ (i : (v : Fin r) → X v) (y : Fin r → Fin 2 → ℤ) : Fin (q + q) → JetLeg × (ℤ × ℤ) :=
      Fin.append
        (fun e => ((jetBlackLabel (w (σ.symm e)), m i (black e)),
          (y (A.blackVertex e) 0 + (x i (black e)).1, y (A.blackVertex e) 1 + (x i (black e)).2)))
        (fun e => ((jetWhiteLabel (w e), m i (white e)),
          (y (A.whiteVertex e) 0 + (x i (white e)).1, y (A.whiteVertex e) 1 + (x i (white e)).2)))
    jetKernelOneStepDatumNormalization A *
      (∑' i : (v : Fin r) → X v, ∑' y : {y : Fin r → (Fin 2 → ℤ) // y root = 0},
        Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (y.val v)) *
          (V i * gaussianMomentCoefficient (jetKernelOneStepCovariance
            (sourceRGShellPairing D (criticalComplexShells D z true j)).value (ξ i y.val)) σ)) =
      jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          if (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 then
            coefficientRgReferenceRoutedSymbol D z j A σ w α u d hd K mask (G.routeMomenta a k)
          else 0) := by
  intro a G π b slot black white retain X x m W V ξ
  rw [coefficientRgReferenceSignedWick_eq_symbolIntegral D z j hz A root σ hc w α u
    d hd K hκ hρ hs hK pin mask hu]
  apply congrArg (fun c : ℂ =>
    jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) * c))
  apply integral_congr_ae
  filter_upwards with k
  exact coefficientRgReferenceWickSymbolImageSum_eq_of_exactSupport D z j hz A root σ hc
    w α u d hd K hExact mask hu k

end TiltedIsing.Impl.RG
