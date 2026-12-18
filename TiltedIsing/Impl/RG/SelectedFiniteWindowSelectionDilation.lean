-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowDensityDilation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareDilation
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import Mathlib.Tactic

/-! # The signed finite-window selection in canonical spatial units -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

private theorem transport_row {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : VectorMeasure X ℂ) (e : X ≃ᵐ X) (O : X → Y) (hO : Measurable O)
    (d : Y → Y) (hd : Measurable d) (hOe : d ∘ O = O ∘ e)
    (F G : X → ℂ) (a b : ℝ) (he : μ.map e = b • ν)
    (hF : F = fun x => a • G (e x)) :
    (((μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map O).map d) =
      (a * b) • (ν.withDensity G (ContinuousLinearMap.mul ℝ ℂ)).map O := by
  rw [vmap_map _ hO hd, hOe, hF, withDensity_smul_density, VectorMeasure.map_smul,
    ← vmap_map _ e.measurable hO, ← map_withDensity_equiv, he, withDensity_smul_measure,
    VectorMeasure.map_smul, smul_smul]

private theorem orderedQuadratic_selected_density (w : Window) (r : ℕ)
    (i : {i // i ∈ referenceUV_bareSelections r 0 2}) (a : Slots 2 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    let c : ℝ := -(s / (packet7C3Parameters w.D).sqrtDisc)
    let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
      (Fin.elim0 : Fin 0 → Bool) i a
    let A' := referenceUV_bareSelectedCoefficient T
      (nativeUVTorusPotential T s (mul_pos hs w.pos) hs) (Fin.elim0 : Fin 0 → Bool) i a
    let G x := (monomialBasis A'.probeSize).coord A'.monomial
      (gaussianCovarianceJointCumulant
        (nativeUVC3TopOccurrenceCovariance T (mul_pos hs w.pos) top 0 M
          A'.blackChirality A'.whiteChirality (A'.blackPosition x) (A'.whitePosition x))
        (A'.occurrences.insertion (gaussianPhysicalSourceVectors id id (A'.retainedProbes x))))
    let F := nativeWindowSelectionDensity w r (Fin.elim0 : Fin 0 → Bool) i a
    F = fun x => (c ^ ((4*r-2)/2) : ℝ) • G (s • x) := by
  intro s T hs c A A' G F
  let G₀ x := (monomialBasis A.probeSize).coord A.monomial
    (gaussianCovarianceJointCumulant
      (nativeUVC3TopOccurrenceCovariance T (mul_pos hs w.pos) top 0 M
        A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x))
      (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x))))
  have hA : A' = { A with measure := A'.measure } := rfl
  have hG : G = G₀ := by
    dsimp only [G, G₀]
    rw [hA]
  rw [hG]
  funext x
  have hdensity := finiteWindow_selectionDensity_eq_dilatedCumulant w Fin.elim0 i a x
    k top M hM hN hk htop
  have hPairs : A.contractedPairs = (4*r-2)/2 := by
    simpa only [Nat.mul_zero, Nat.add_zero] using
      referenceUV_bareSelected_contractedPairs w.L (referenceUV_gaussianTorusPotential w.L)
        (Fin.elim0 : Fin 0 → Bool) i a
  have hscale : (-((s : ℂ) / ((packet7C3Parameters w.D).sqrtDisc : ℂ))) ^
      A.contractedPairs = ((c ^ ((4*r-2)/2) : ℝ) : ℂ) := by
    rw [hPairs]
    simp only [c, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_div]
  exact hdensity.trans (congrArg (fun d : ℂ => d * G₀ (s • x)) hscale)

/-- A signed quadratic selection of the finite-window logarithm. -/
noncomputable def finiteWindow_orderedQuadraticSelection (w : Window) (r : ℕ) (a : Slots 2 0)
    (i : {i // i ∈ referenceUV_bareSelections r 0 2}) : VM 2 0 :=
  let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
    (Fin.elim0 : Fin 0 → Bool) i a
  (A.measure.withDensity (nativeWindowSelectionDensity w r Fin.elim0 i a)
    (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor a ∘ A.positions)

/-- A signed quadratic selection of the canonical band cumulant. -/
noncomputable def finiteWindow_topQuadraticSelection (T : ℝ) (hT : 0 < T)
    (v : ReferenceUVSquareTorus T → ℂ) (top : NativeUVC3TopDilation) (M r : ℕ)
    (a : Slots 2 0) (i : {i // i ∈ referenceUV_bareSelections r 0 2}) : VM 2 0 :=
  let A := referenceUV_bareSelectedCoefficient T v (Fin.elim0 : Fin 0 → Bool) i a
  let G x := (monomialBasis A.probeSize).coord A.monomial
    (gaussianCovarianceJointCumulant
      (nativeUVC3TopOccurrenceCovariance T hT top 0 M
        A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x))
      (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x))))
  (A.measure.withDensity G (ContinuousLinearMap.mul ℝ ℂ)).map
    (referenceUV_reanchor a ∘ A.positions)

/-- The pinned quadratic selection in the dilated window retains its signed covariance factor. -/
theorem finiteWindow_orderedQuadraticSelection_map_smul (w : Window) (r : ℕ)
    (i : {i // i ∈ referenceUV_bareSelections r 0 2}) (a : Slots 2 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hT : 1 ≤ (packet7InitialRadius w.D / 2) * w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    let c : ℝ := -(s / (packet7C3Parameters w.D).sqrtDisc)
    let J := (s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r-1)
    (finiteWindow_orderedQuadraticSelection w r a i).map (fun x => s • x) =
      (c ^ ((4*r-2)/2) * J) •
        finiteWindow_topQuadraticSelection T (mul_pos hs w.pos)
          (nativeUVTorusPotential T s (mul_pos hs w.pos) hs) top M r a i := by
  classical
  intro s T hs c J
  let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
    (Fin.elim0 : Fin 0 → Bool) i a
  let A' := referenceUV_bareSelectedCoefficient T
    (nativeUVTorusPotential T s (mul_pos hs w.pos) hs) (Fin.elim0 : Fin 0 → Bool) i a
  let G x := (monomialBasis A'.probeSize).coord A'.monomial
    (gaussianCovarianceJointCumulant
      (nativeUVC3TopOccurrenceCovariance T (mul_pos hs w.pos) top 0 M
        A'.blackChirality A'.whiteChirality (A'.blackPosition x) (A'.whitePosition x))
      (A'.occurrences.insertion (gaussianPhysicalSourceVectors id id (A'.retainedProbes x))))
  let O := referenceUV_reanchor a ∘ A'.positions
  let F := nativeWindowSelectionDensity w r (Fin.elim0 : Fin 0 → Bool) i a
  let B := ContinuousLinearMap.mul ℝ ℂ
  change ((A.measure.withDensity F B).map O).map (fun x => s • x) =
    (c ^ ((4*r-2)/2) * J) • (A'.measure.withDensity G B).map O
  let e : ReferenceUVBarePositions r 0 ≃ᵐ ReferenceUVBarePositions r 0 :=
    MeasurableEquiv.smul₀ s hs.ne'
  have hμ : A.measure.map e = J • A'.measure := by
    change (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L)
      (referenceUV_bareOutputSite i a)).map e =
        J • referenceUV_barePinnedMeasure T (nativeUVTorusPotential T s (mul_pos hs w.pos) hs)
          (referenceUV_bareOutputSite i a)
    exact finiteWindow_barePinnedMeasure_map_smul w.L s hL hs hT
      (referenceUV_bareOutputSite i a)
  have hd : F = fun x => (c ^ ((4*r-2)/2) : ℝ) • G (e x) :=
    orderedQuadratic_selected_density w r i a k top M hM hN hk htop
  have hm : Measurable (O) := (referenceUV_reanchor_measurable a).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have ho : (fun x => s • O x) = O ∘ e := by
    funext x b
    change s • (x (referenceUV_bareOutputSite i b) - x (referenceUV_bareOutputSite i a)) =
      s • x (referenceUV_bareOutputSite i b) - s • x (referenceUV_bareOutputSite i a)
    exact smul_sub _ _ _
  exact transport_row A.measure A'.measure e O hm (fun x => s • x)
    (measurable_const_smul _) ho F G _ J hμ hd

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
