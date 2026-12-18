-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLineDilation
import TiltedIsing.Impl.RG.ReferenceUVTorusDilationLog

/-! # Signed finite-window logarithmic density in the canonical band -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

/-- The actual finite-window log density is the corresponding canonical signed
cumulant at dilated positions. Each contracted pair supplies a negative
factor of the spatial scale divided by the discriminant square root. -/
theorem finiteWindow_selectionDensity_eq_dilatedCumulant (w : Window) {r f q : ℕ}
    (χ : Fin q → Bool) (i : {i // i ∈ referenceUV_bareSelections r q f})
    (a : Slots f q) (x : ReferenceUVBarePositions r q)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hT := mul_pos (Packet7R1.packet7InitialRadius_half_pos w.D) w.pos
    let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L) χ i a
    let K := (Matrix.of fun i l => if A.blackChirality i = A.whiteChirality l then
      nativeLine w (A.blackChirality i) (A.blackPosition x i - A.whitePosition x l) else 0)
    (monomialBasis A.probeSize).coord A.monomial
      ((MvPowerSeries.coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))))
        (referenceUV_finiteLog (r+q) (referenceUV_gaussianPartitionSeries K
          (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x)))
          (A.occurrences.insertion_parityMap _ A.evenWords) - 1)) :
          Grassmann.Algebra.even A.probeSize) : Grassmann.Algebra A.probeSize) =
      (-((s : ℂ) / ((packet7C3Parameters w.D).sqrtDisc : ℂ))) ^ A.contractedPairs *
      (monomialBasis A.probeSize).coord A.monomial
        (gaussianCovarianceJointCumulant
          (nativeUVC3TopOccurrenceCovariance T hT top 0 M A.blackChirality A.whiteChirality
            (A.blackPosition (s • x)) (A.whitePosition (s • x)))
          (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x)))) := by
  intro s T hT A K
  let c : ℂ := -((s : ℂ) / ((packet7C3Parameters w.D).sqrtDisc : ℂ))
  let C := nativeUVC3TopOccurrenceCovariance T hT top 0 M A.blackChirality A.whiteChirality
    (A.blackPosition (s • x)) (A.whitePosition (s • x))
  have hC : K = c • C := by
    ext i l
    change (if A.blackChirality i = A.whiteChirality l then
      nativeLine w (A.blackChirality i) (A.blackPosition x i - A.whitePosition x l)
      else 0) = c * (C i l)
    by_cases h : A.blackChirality i = A.whiteChirality l
    · rw [ite_eq_left h]
      have hb : A.blackPosition (s • x) i = s • A.blackPosition x i := rfl
      have hw : A.whitePosition (s • x) l = s • A.whitePosition x l := rfl
      simp only [C, nativeUVC3TopOccurrenceCovariance, Matrix.of_apply, ite_eq_left h,
        hb, hw, ← smul_sub, c, neg_mul_neg]
      exact nativeLine_eq_dilatedTopBand w _ _ k top M hM hN hk htop
    · simp [C, nativeUVC3TopOccurrenceCovariance, h]
  rw [hC]
  have hLog := referenceUV_gaussianPartitionSeries_log_coeff (V := Fin (r+q)) (c • C)
    (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x)))
    (A.occurrences.insertion_parityMap _ A.evenWords)
  simp only [Fintype.card_fin] at hLog
  rw [hLog]
  exact A.logCoord_covariance_smul C c x

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
