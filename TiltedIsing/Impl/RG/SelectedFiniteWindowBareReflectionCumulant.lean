-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareReflectionSign
public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareReflectionInsertion
public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareDensityReflection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedBalancedRoleTransport

/-! # Read the selected bare logarithm on the common counted role carrier -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Packet3 Grassmann TiltedIsing.Impl.Reference.Packet7R1

private theorem relabel_trans {V : Type*} [Fintype V] [LinearOrder V] {a b c : ℕ}
    (A : GaussianOccurrenceFamily V a) (e : Fin b ≃ Fin a) (p : Fin c ≃ Fin b) :
    firstTreeOccurrenceRelabel (firstTreeOccurrenceRelabel A e) p =
      firstTreeOccurrenceRelabel A (p.trans e) := by
  simp only [firstTreeOccurrenceRelabel, List.map_map, Function.comp_def]
  rfl

private theorem castProbeVectors (k : ℕ) {t f : ℕ} (ht : t = f) :
    (gaussianPhysicalSourceVectors (id : Fin k → Fin k) id
      (fun i : Fin t => blackVector (i.cast ht))) ∘
      (finCongr (congrArg (k+k+·) ht.symm)) =
        gaussianPhysicalSourceVectors id id (renormalizedExternalVectors f) := by
  subst t
  rfl

/-- The actual finite logarithm on a retained UV selection equals the
normalized cumulant on its counted role carrier. Both sides use the
same ordered black probes and extract their full exterior monomial. -/
theorem finiteWindow_bareSelection_bandLog_eq_countedCumulant
    {r f k : ℕ} (w : Window) (s : {s // s ∈ referenceUV_bareSelections r 0 f})
    (hB : firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack = k)
    (hW : firstTreeRoleCount (referenceUV_bareRole s.val) .fastWhite = k)
    (hE : firstTreeRoleCount (referenceUV_bareRole s.val) .external = f)
    (j : Slots f 0) (K : Bool → ℝ × ℝ → ℂ) (x : ReferenceUVBarePositions r 0) :
    let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
      Fin.elim0 s j
    let E := (jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)).symm
    let e := uvCountedBalancedRoleEnum (referenceUV_bareRole s.val) hB hW hE
    let b (i : Fin k) := E (e (Fin.castAdd f (Fin.castAdd k i)))
    let w' (i : Fin k) := E (e (Fin.castAdd f (Fin.natAdd k i)))
    let C := referenceUV_bandOccurrenceCovariance K
      (referenceUV_bareChirality Fin.elim0 ∘ b) (referenceUV_bareChirality Fin.elim0 ∘ w')
      (fun i => x (referenceUV_bareSite (b i))) (fun i => x (referenceUV_bareSite (w' i)))
    A.bandLogDensity K x =
      renormalizedVertexCumulant
        (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (referenceUV_bareDegree r 0)) e) C := by
  subst k
  intro A E e b w' C
  let role := referenceUV_bareRole s.val
  have hs := (Finset.mem_filter.mp s.property).2
  let k := firstTreeRoleCount role .fastBlack
  let t := firstTreeRoleCount role .external
  let o := firstTreeBalancedRoleEnum role hs.1
  let A₀ := jetKernelOneStepInputFamily (referenceUV_bareDegree r 0)
  let c : Fin (k+k+f) ≃ Fin (k+k+t) := finCongr (congrArg (k+k+·) hE.symm)
  have hEnum : e = c.trans o := by rfl
  have hBcast (i : Fin k) :
      c (Fin.castAdd f (Fin.castAdd k i)) = Fin.castAdd t (Fin.castAdd k i) := Fin.ext rfl
  have hWcast (i : Fin k) :
      c (Fin.castAdd f (Fin.natAdd k i)) = Fin.castAdd t (Fin.natAdd k i) := Fin.ext rfl
  have hCov : C = referenceUV_bandOccurrenceCovariance K A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x) := by
    ext i l
    simp only [C, b, w', E, hEnum, Equiv.trans_apply, hBcast, hWcast]
    rfl
  have hA : A.occurrences = firstTreeOccurrenceRelabel A₀ o := rfl
  have hV : gaussianPhysicalSourceVectors (id : Fin k → Fin k) id (A.retainedProbes x) ∘ c =
      gaussianPhysicalSourceVectors id id (renormalizedExternalVectors f) :=
    castProbeVectors k hE
  simp only [ReferenceUVSelectedCoefficient.bandLogDensity,
    referenceUV_gaussianPartitionSeries_log_coeff, renormalizedVertexCumulant]
  have hIns : (firstTreeOccurrenceRelabel A₀ e).insertion
      (gaussianPhysicalSourceVectors id id (renormalizedExternalVectors f)) =
        A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x)) := by
    rw [hEnum, ← relabel_trans, ← hV, hA]
    funext i
    exact firstTreeOccurrenceRelabel_insertion _ _ _ i
  rw [hCov, hIns]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
