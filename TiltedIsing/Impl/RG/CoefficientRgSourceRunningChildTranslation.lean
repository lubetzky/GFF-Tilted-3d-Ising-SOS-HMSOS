-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation

/-! # Anchoring the running mixed children -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge

/-- After translating the physical sources and the fermion positions
together, a sourced Taylor child acquires only the unit Fermi character.
This lets the fixed-position tree estimate anchor any running child at
a fermion pivot (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
private theorem norm_runningSourceTupleReadout_translate_of_analytic
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (j k : ℕ) (α : Fin k → JetLeg) (x : Fin k → ℤ × ℤ)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (d : HexCoord) :
    let w := movingFirstStepBulkKernel Q K L M sites y
    let δ (E : Finset CoefficientRgEdge) := sourceRGSourceFieldDifference D g H V (F := E)
      (coefficientRgFirstStepSourceField w D.shell.p) j
    (∀ E x', AnalyticAt ℂ (fun A => δ E A k α x') 0) →
    ‖coefficientRgSourceTupleReadout
      (fun E A => δ E A k α (fun i => x i + selectedPatchFourierCoord d))
        (fun i => ((e i).1 + d, (e i).2))‖ =
    ‖coefficientRgSourceTupleReadout (fun E A => δ E A k α x) e‖ := by
  classical
  intro w δ hAnalytic
  let t := selectedPatchFourierCoord d
  let e' := movingSourceEdgeShift d ∘ e
  let E := coefficientRgSourceTupleSupport e
  let E' := coefficientRgSourceTupleSupport e'
  have hE : E' = E.map (movingSourceEdgeShift d).toEmbedding := by
    dsimp only [E, E', e', coefficientRgSourceTupleSupport]
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  let b := initialSourceShift d hE
  let A := initialSourceShiftField b
  let G (B : CoefficientRgFiniteSource E) := δ E B k α x
  let G' (B : CoefficientRgFiniteSource E') := δ E' B k α (fun i => x i + t)
  let phase := renormalizedLatticeCharacter (jetWordMomentum D.shell.p α) t
  let f (i : Fin m) : E := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg : G' ∘ A = fun B => phase • G B := by
    funext B
    have hδ : SourceRGRawTranslates D.shell.p t
        (coefficientRgFirstStepSourceField w D.shell.p (A B))
        (coefficientRgFirstStepSourceField w D.shell.p B) := by
      intro n a u
      have h := initialSourceShift_field w d
        (fun S hS v => movingFirstStepBulkKernel_translate Q K L M sites y d S hS v)
        D.shell.p n a u hE B
      have hphase : infraredFermiPhase D.shell.p (fun i => (a i).1) (fun _ => t) =
          renormalizedLatticeCharacter (jetWordMomentum D.shell.p a) t := by
        rw [show (fun _ : Fin n => t) = (fun _ => (0 : ℤ × ℤ) + t) by simp,
          infraredFermiPhase_translate]
        simp [infraredFermiPhase, rgIntegerDisplacement, sourceMomentumDot, jetWordMomentum,
          renormalizedLatticeCharacter]
      change coefficientRgFirstStepSourceField w D.shell.p (A B) n a (fun i => u i + t) =
        infraredFermiPhase D.shell.p (fun i => (a i).1) (fun _ => t) *
          coefficientRgFirstStepSourceField w D.shell.p B n a u at h
      rw [hphase, mul_comm] at h
      exact h
    have h := sourceRGSourceFieldDifference_translate D g H V _ _ t B (A B) hδ j k α x
    exact h.trans (mul_comm _ _)
  obtain ⟨p, r, hp⟩ := hAnalytic E' (fun i => x i + t)
  have hA (i : Fin m) : A (Pi.single (f i) 1) = Pi.single (b (f i)) 1 := by
    funext l
    change (Pi.single (f i) 1 : CoefficientRgFiniteSource E) (b.symm l) = _
    by_cases hl : l = b (f i)
    · subst l
      simp
    · have hn : b.symm l ≠ f i := fun h => hl (b.symm_apply_eq.mp h)
      simp [Pi.single_eq_of_ne, hn, hl]
  have ht := coefficientRgSourceTaylorReadout_eq_of_extension A Metric.isOpen_eball
    (Metric.mem_eball_self hp.r_pos) hp.analyticOnNhd.contDiffOn_of_completeSpace
    (Eventually.of_forall (fun B => congrFun hg.symm B)) f (fun i => b (f i)) hA
  change ‖coefficientRgSourceTaylorReadout G' (fun i => b (f i))‖ =
    ‖coefficientRgSourceTaylorReadout G f‖
  rw [← ht]
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_const_smul_apply' (hAnalytic E x).contDiffAt]
  have hphase : ‖phase‖ = 1 := renormalizedLatticeCharacter_norm _ _
  simp only [smul_apply, smul_eq_mul, norm_mul, hphase, one_mul]
  rfl

/-- The actual mixed children obey the translation law used by the
pinned merger channel at every shell. The ordinary case uses the
sampled jet's character and the sourced case uses its ordered
Taylor coefficient (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem norm_sourceRGMixedRunningChild_translate_of_analytic
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (j : ℕ) {k m : ℕ} (mask : (Fin k → JetLeg) → Prop)
    (α : Fin k → JetLeg) (x : Fin k → ℤ × ℤ) (e : Fin m → CoefficientRgEdge) (d : HexCoord) :
    let w := movingFirstStepBulkKernel Q K L M sites y
    (∀ (E : Finset CoefficientRgEdge) x', AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A k α x') 0) →
    ‖sourceRGMixedRunningChild D g H V w j mask α (fun i => x i + selectedPatchFourierCoord d)
        (fun i => ((e i).1 + d, (e i).2))‖ =
      ‖sourceRGMixedRunningChild D g H V w j mask α x e‖ := by
  classical
  intro w hAnalytic
  unfold sourceRGMixedRunningChild
  by_cases hmask : mask α
  · simp only [ite_eq_left hmask]
    by_cases hm : m = 0
    · simp only [ite_eq_left hm, (sourceRGSourceFreeInput D g H V j).translate,
        norm_mul, renormalizedLatticeCharacter_norm, mul_one]
    · simp only [ite_eq_right hm]
      exact norm_runningSourceTupleReadout_translate_of_analytic Q K L M sites y
        D g H V j k α x e d hAnalytic
  · simp only [ite_eq_right hmask]

end TiltedIsing.Impl.RG

end
