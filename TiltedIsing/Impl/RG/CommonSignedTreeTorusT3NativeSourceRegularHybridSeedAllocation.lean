-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedWinding
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumPlanarEngineering
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCoefficientCombinatorics
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumNativeFibre
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumAllocationLift
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import all TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
import Mathlib.Tactic

/-! # Seed versions of the native allocation identities

Seed versions (source seed `δ₀` in place of the first-step field
`coefficientRgFirstStepSourceField w D.shell.p`) of

* `hmsosSampledShell_gaugedRunningChild_taylor_eq_intrinsic`
  (`hmsosSampledShell_seedRunningChild_taylor_eq_intrinsic`);
* `hmsosSampledShell_nativeVacuumTaylor_eq_allocations`
  (`hmsosSampledShell_seedNativeVacuumTaylor_eq_allocations`);
* `hmsosSampledShell_nativeVacuumTsum_eq_allocations`
  (`hmsosSampledShell_seedNativeVacuumTsum_eq_allocations`);
* `hmsosSampledShell_vacuumWindingAllocation_split_of_childLifts`
  (`hmsosSampledShell_seedWindingAllocation_split_of_childLifts`).

The canonical proofs use two properties of the first-step seed: it vanishes at zero
source, and it is compatible with extension of the edge support. The seed versions take
these as the hypotheses `h0` and `hext`; for the native seed they are
`Packet8NativeTrajectoryAt.sourceField_zero` and `…sourceField_extend`
(`Packet8NativeTrajectoryAt.seed_zero`, `…seed_extendTo` below). The proofs are the
canonical ones with the seed substituted.
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer Grassmann MeasureTheory
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Seed version of `hmsosSampledShell_gaugedRunningChild_taylor_eq_intrinsic`. -/
theorem hmsosSampledShell_seedRunningChild_taylor_eq_intrinsic
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0)
    (hext : ∀ {S E : Finset CoefficientRgEdge} (_ : S ⊆ E) (A : CoefficientRgFiniteSource S),
      δ₀ E (coefficientRgSourceExtendTo S E A) = δ₀ S A)
    (j : ℕ) {E : Finset CoefficientRgEdge} {n m : ℕ}
    (mask : (Fin n → JetLeg) → Prop) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (c : ℂ) (e : Fin m → E) :
    let F (S : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource S) :=
      sourceRGSourceFieldDifference D g H V (δ₀ S) j A n α x
    let O := (sourceRGSourceFreeInput D g H V j).value n α x
    ∀ {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ} {R : ℝ≥0∞},
      HasFPowerSeriesOnBall (F E) p 0 R →
      coefficientRgSourceTaylorReadout (fun A => c * (if mask α then O + F E A else 0)) e =
        c * sourceRGSeedMixedRunningChild D g H V δ₀ j mask α x (Subtype.val ∘ e) := by
  intro F O p R hP
  by_cases hMask : mask α
  · rw [sourceRGSeedMixedRunningChild, ite_eq_left hMask]
    by_cases hm : m = 0
    · subst m
      have hz : F E 0 = 0 := by
        have h := sourceRGSourceFieldDifference_zero D g H V _ (h0 E) j
        exact congrFun (congrFun (congrFun h n) α) x
      rw [coefficientRgSourceTaylorReadout_zero_order]
      simp only [ite_eq_left hMask, eq_self, ite_true, hz, add_zero, O]
    · have hF : ∀ {S} (_ : S ⊆ E) (A : CoefficientRgFiniteSource S),
          F S A = F E (coefficientRgSourceExtendTo S E A) := by
        intro S hSE A
        have h := sourceRGSourceFieldDifference_comp D g H V (δ₀ S) (δ₀ E)
          (coefficientRgSourceExtendTo S E) (fun A' => hext hSE A') j A
        exact congrFun (congrFun (congrFun h.symm n) α) x
      have hTuple := sourceTupleReadout_eq_on_of_powerSeries F hP hF e
      rw [ite_eq_right hm]
      have he : (fun A : CoefficientRgFiniteSource E => c * (if mask α then O + F E A else 0)) =
          fun A => c • (O + F E A) := by
        funext A
        rw [ite_eq_left hMask, smul_eq_mul]
      rw [he]
      change coefficientRgSourceTaylorReadout (fun A => c • (O + F E A)) e =
        c * coefficientRgSourceTupleReadout F (Subtype.val ∘ e)
      rw [hTuple]
      unfold coefficientRgSourceTaylorReadout
      have hAdd : iteratedFDeriv ℂ m (fun t => O + F E t) 0 =
          iteratedFDeriv ℂ m (fun _ : CoefficientRgFiniteSource E => O) 0 +
            iteratedFDeriv ℂ m (F E) 0 :=
        iteratedFDeriv_add_apply contDiffAt_const hP.analyticAt.contDiffAt
      rw [iteratedFDeriv_const_smul_apply' (analyticAt_const.fun_add hP.analyticAt).contDiffAt,
        hAdd, iteratedFDeriv_const_of_ne hm]
      simp only [Pi.zero_apply, zero_add, smul_apply, smul_eq_mul, mul_left_comm]
  · simp only [sourceRGSeedMixedRunningChild, ite_eq_right hMask, mul_zero]
    by_cases hm : m = 0
    · subst m
      exact coefficientRgSourceTaylorReadout_zero_order _ e
    · unfold coefficientRgSourceTaylorReadout
      rw [iteratedFDeriv_const_of_ne hm]
      exact mul_zero _

/-- Seed version of `hmsosSampledShell_nativeVacuumTaylor_eq_allocations`. -/
theorem hmsosSampledShell_seedNativeVacuumTaylor_eq_allocations
    (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0)
    (hext : ∀ {S E : Finset CoefficientRgEdge} (_ : S ⊆ E) (A : CoefficientRgFiniteSource S),
      δ₀ E (coefficientRgSourceExtendTo S E A) = δ₀ S A)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) {ρ cg : ℝ} (hρ : 0 < ρ) (hc : 0 < cg)
    {r m : ℕ} (t : SourceRGVacuumColorDatum (r + 1))
    {E : Finset CoefficientRgEdge} (e : Fin (m + 1) → E) :
    let δ := sourceRGSourceFieldDifference D g H V (δ₀ E) j
    (∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => δ A n α x) p 0 R) →
    let role := jetKernelOneStepInputRole t.selection
      (fun i l => jetKernelOneStepColorRepresentative (t.color i l))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    ∀ z : Fin (q + q) → JetLeg × (ℤ × ℤ),
    let Z := Fin.append z (fun l : Fin n => (Fin.cast t.vacuum l).elim0)
    let M := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty
    let s := infraredScale D.shell j
    let G := fun l v : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
      jetKernelOneStepUnitPairing s cg (sourceRGPairing D g j).value l v
    let J := jetKernelOneStepCovariance G z
    let c := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let labels (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (Fintype.equivFin {l : Fin (m + 1) // owner l = i}).symm
    let child (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      hmsosSampledShell_planarVacuumChild τ ρ s
        (fun a x => sourceRGSeedMixedRunningChild D g H V δ₀ j (t.mask i) a x
          (fun l => (e (labels owner i l).val).val))
        (fun l => (Z ((t.family.words i).get l)).1)
        (fun l => (Z ((t.family.words i).get l)).2)
    (∑ b : M, coefficientRgSourceTaylorReadout
      (fun A => sourceRGRunningVacuumTerm D g H V (δ₀ E) j A ⟨r, t, b, z⟩) e) =
      ∑ owner : Fin (m + 1) → Fin (r + 1),
        ((∏ i, ((Fintype.card {l : Fin (m + 1) // owner l = i}).factorial : ℂ)) /
          ((m + 1).factorial : ℂ)) *
        ((c * ∏ i, child owner i) *
          ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
            renormalizedVertexBBFChannel t.family J h.1.val h.2.val) := by
  intro δ hSeries role q n z Z M s G J c labels child
  have hZ : jetKernelOneStepOccurrences z (fun i => (Fin.cast t.vacuum i).elim0)
      (fun i => (Fin.cast t.vacuum i).elim0) = Z := by
    unfold jetKernelOneStepOccurrences Z
    apply congrArg (Fin.append z)
    funext i
    exact (Fin.cast t.vacuum i).elim0
  let U := (sourceRGSourceFreeInput D g H V j).value
  let α (i : Fin (r + 1)) (l : Fin (t.family.words i).length) := (Z ((t.family.words i).get l)).1
  let x (i : Fin (r + 1)) (l : Fin (t.family.words i).length) := (Z ((t.family.words i).get l)).2
  let unit (i : Fin (r + 1)) :=
    hmsosSampledShell_planarVacuumChild τ ρ s (fun _ _ => 1) (α i) (x i)
  let ord (i : Fin (r + 1)) :=
    unit i * if t.mask i (α i) then U _ (α i) (x i) else 0
  let mark (i : Fin (r + 1)) (A : CoefficientRgFiniteSource E) :=
    unit i * if t.mask i (α i) then δ A _ (α i) (x i) else 0
  let W := ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
    renormalizedVertexBBFChannel t.family J h.1.val h.2.val
  have hMark (i : Fin (r + 1)) : AnalyticAt ℂ (mark i) 0 := by
    unfold mark
    split_ifs
    · obtain ⟨p, R, hp⟩ := hSeries _ (α i) (x i)
      exact analyticAt_const.fun_mul hp.analyticAt
    · exact analyticAt_const
  let term (b : M) (A : CoefficientRgFiniteSource E) :=
    (c * W) * ∏ i, if i ∈ b.val then mark i A else ord i
  have hTerm (b : M) : AnalyticAt ℂ (term b) 0 := by
    apply analyticAt_const.fun_mul
    apply Finset.univ.analyticAt_fun_prod
    intro i _
    split_ifs
    · exact hMark i
    · exact analyticAt_const
  have hRow (b : M) (A : CoefficientRgFiniteSource E) :
      sourceRGRunningVacuumTerm D g H V (δ₀ E) j A ⟨r, t, b, z⟩ = term b A := by
    rw [hmsosSampledShell_runningVacuumTerm_eq_planarEngineering D g H V _ j A ⟨r, t, b, z⟩ τ hρ hc]
    change c * (_ * W) = (c * W) * _
    rw [mul_comm (_ : ℂ) W, ← mul_assoc]
    apply congrArg ((c * W) * ·)
    rw [hZ]
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ b.val
    · simp only [sourceRGRawMaskedInput, hi, ite_true, mark, unit,
        hmsosSampledShell_planarVacuumChild, mul_one, δ, s, α, x]
    · simp only [sourceRGRawMaskedInput, hi, ite_false, ord, unit, U,
        hmsosSampledShell_planarVacuumChild, mul_one, s, α, x]
  have hRows (b : M) :
      (fun A => sourceRGRunningVacuumTerm D g H V (δ₀ E) j A ⟨r, t, b, z⟩) = term b :=
    funext (hRow b)
  simp only [hRows]
  rw [← hmsosSampledShell_vacuumTaylorReadout_sum term hTerm e]
  change coefficientRgSourceTaylorReadout (fun A => ∑ b : M,
    (c * W) * ∏ i, if i ∈ b.val then mark i A else ord i) e = _
  refine (hmsosSampledShell_markedProductTaylor_eq_allocations ord mark hMark e (c * W)).trans ?_
  apply Finset.sum_congr rfl
  intro owner _
  have hChild (i : Fin (r + 1)) :
      coefficientRgSourceTaylorReadout (fun A => ord i + mark i A)
        (fun l => e (labels owner i l).val) = child owner i := by
    have he : (fun A => ord i + mark i A) = fun A => unit i *
        (if t.mask i (α i) then U _ (α i) (x i) + δ A _ (α i) (x i) else 0) := by
      funext A
      by_cases hm : t.mask i (α i)
      · simp only [ord, mark, hm, ite_true, mul_add]
      · simp only [ord, mark, hm, ite_false, mul_zero, add_zero]
    rw [he]
    obtain ⟨p, R, hp⟩ := hSeries _ (α i) (x i)
    have h := hmsosSampledShell_seedRunningChild_taylor_eq_intrinsic D g H V δ₀ h0 hext j
      (t.mask i) (α i) (x i) (unit i) (fun l => e (labels owner i l).val) hp
    simpa only [U, δ, unit, child, hmsosSampledShell_planarVacuumChild, mul_one, α, x,
      Function.comp_def] using h
  rw [Finset.prod_congr rfl (fun i _ => hChild i)]
  change _ * ((c * W) * _) = _ * ((c * _) * W)
  ac_rfl

/-- Seed version of `hmsosSampledShell_nativeVacuumTsum_eq_allocations`. -/
theorem hmsosSampledShell_seedNativeVacuumTsum_eq_allocations
    (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0)
    (hext : ∀ {S E : Finset CoefficientRgEdge} (_ : S ⊆ E) (A : CoefficientRgFiniteSource S),
      δ₀ E (coefficientRgSourceExtendTo S E A) = δ₀ S A)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) {ρ cg : ℝ} (hρ : 0 < ρ) (hc : 0 < cg)
    {r m : ℕ} (t : SourceRGVacuumColorDatum (r + 1))
    {E : Finset CoefficientRgEdge} (e : Fin (m + 1) → E) :
    let δ := sourceRGSourceFieldDifference D g H V (δ₀ E) j
    (∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => δ A n α x) p 0 R) →
    let role := jetKernelOneStepInputRole t.selection
      (fun i l => jetKernelOneStepColorRepresentative (t.color i l))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let M := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty
    let native (b : M) (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm D g H V (δ₀ E) j A ⟨r, t, b, z⟩) e
    Summable (fun v : M × (Fin (q + q) → JetLeg × (ℤ × ℤ)) => ‖native v.1 v.2‖) →
    let s := infraredScale D.shell j
    let G := fun l v : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
      jetKernelOneStepUnitPairing s cg (sourceRGPairing D g j).value l v
    let c := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let labels (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (Fintype.equivFin {l : Fin (m + 1) // owner l = i}).symm
    (∑' v : M × (Fin (q + q) → JetLeg × (ℤ × ℤ)), native v.1 v.2) =
      ∑' z : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
        ∑ owner : Fin (m + 1) → Fin (r + 1),
          ((∏ i, ((Fintype.card {l : Fin (m + 1) // owner l = i}).factorial : ℂ)) /
            ((m + 1).factorial : ℂ)) *
          (∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
            let J := jetKernelOneStepCovariance G (z ∘ Fin.castAdd n)
            let endpt (i : Fin (r + 1)) := hmsosSampledShell_planarVacuumChild τ ρ s
              (fun a x => sourceRGSeedMixedRunningChild D g H V δ₀ j (t.mask i) a x
                (fun l => (e (labels owner i l).val).val))
              (fun l => (z ((t.family.words i).get l)).1)
              (fun l => (z ((t.family.words i).get l)).2)
            (c * ∏ i, endpt i) * renormalizedVertexBBFChannel t.family J h.1.val h.2.val) := by
  intro δ hSeries role q n M native hNative s G c labels
  let X := Fin (q + q) → JetLeg × (ℤ × ℤ)
  let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
  let eqv : X ≃ Z := hmsosSampledShell_vacuumFastOccurrencesEquiv t.vacuum _
  let g₁ (z : Z) :=
    let J := jetKernelOneStepCovariance G (z ∘ Fin.castAdd n)
    ∑ owner : Fin (m + 1) → Fin (r + 1),
      ((∏ i, ((Fintype.card {l : Fin (m + 1) // owner l = i}).factorial : ℂ)) /
        ((m + 1).factorial : ℂ)) *
        ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
          let endpt (i : Fin (r + 1)) := hmsosSampledShell_planarVacuumChild τ ρ s
            (fun a x => sourceRGSeedMixedRunningChild D g H V δ₀ j (t.mask i) a x
              (fun l => (e (labels owner i l).val).val))
            (fun l => (z ((t.family.words i).get l)).1)
            (fun l => (z ((t.family.words i).get l)).2)
          (c * ∏ i, endpt i) * renormalizedVertexBBFChannel t.family J h.1.val h.2.val
  have hAbs' (b : M) : Summable (fun z : X => ‖native b z‖) :=
    ((summable_prod_of_nonneg (fun v : M × X => norm_nonneg (native v.1 v.2))).mp hNative).1 b
  have hLocal (z : X) : (∑ b : M, native b z) = g₁ (eqv z) := by
    have hz : (Fin.append z (fun l : Fin n => (Fin.cast t.vacuum l).elim0)) ∘ Fin.castAdd n = z :=
      funext (Fin.append_left _ _)
    have hWord : eqv z = Fin.append z (fun l : Fin n => (Fin.cast t.vacuum l).elim0) := rfl
    refine (hmsosSampledShell_seedNativeVacuumTaylor_eq_allocations D g H V δ₀ h0 hext τ j hρ hc
      t e hSeries z).trans ?_
    simp only [g₁, hWord, hz, Finset.mul_sum]
    rfl
  calc
    _ = ∑' b : M, ∑' z : X, native b z := hNative.of_norm.tsum_prod
    _ = ∑' z : X, ∑ b : M, native b z :=
      (tsum_fintype _).trans (Summable.tsum_finsetSum
        (fun b _ => (hAbs' b).of_norm)).symm
    _ = ∑' z : X, g₁ (eqv z) := tsum_congr hLocal
    _ = ∑' z : Z, g₁ z := eqv.tsum_eq g₁

/-- Seed version of `hmsosSampledShell_vacuumWindingAllocation_split_of_childLifts`. -/
theorem hmsosSampledShell_seedWindingAllocation_split_of_childLifts
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ i x, ‖τ i x‖ = 1)
    (j : ℕ) (κ c₁ cΓ ρ cg : ℝ)
    (hm : jetWickAdaptedRadius D j < Real.pi) (hg : SourceRGShellBounds D j κ c₁ cΓ (g j))
    (hcost : cΓ ≤ cg) (hc : 0 < cg)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    ∀ (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Q[Γ]),
    (∀ i : Fin q, (α (Fin.castAdd n (Fin.castAdd q i))).1.val % 2 = 0) →
    (∀ i : Fin q, (α (Fin.castAdd n (Fin.natAdd q i))).1.val % 2 = 1) →
    ∀ (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
      (base : Fin (r + 1) → ℤ × ℤ),
    (∀ i, (base i : Q[Γ]) = x ((d.family.words i).get (pivot i))) →
    ∀ value : Fin (r + 1) → ℂ,
    let pins := Finset.univ.image owner
    let root := owner 0
    let s := infraredScale D.shell j
    let child (i : Fin (r + 1)) (y : Fin (d.family.words i).length → ℤ × ℤ) :=
      let label := (Fintype.equivFin {k : Fin (m + 1) // owner k = i}).symm
      hmsosSampledShell_planarVacuumChild τ ρ s
        (fun a z => sourceRGSeedMixedRunningChild D g H V δ₀ j (d.mask i) a z
          (fun k => e (label k).val))
        (fun k => α ((d.family.words i).get k)) y
    let Y (i : Fin (r + 1)) := {z : Fin (d.family.words i).length → ℤ × ℤ //
      (∀ l, (z l : Q[Γ]) = x ((d.family.words i).get l)) ∧
        (i ∉ pins → z (pivot i) = base i)}
    (∀ i, i ∉ pins → ∀ z b, child i (fun l => z l + b) = child i z) →
    (∀ i, Summable fun z : Y i => ‖child i z.val‖) →
    (∀ i, HasSum (fun z : Y i => child i z.val) (value i)) →
    let X := {z : Fin (q + q + n) → ℤ × ℤ // ∀ l, (z l : Q[Γ]) = x l}
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let zeroImage : Image := ⟨0, rfl, fun _ _ => rfl⟩
    let factor := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let U := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
    let J := jetKernelOneStepCovariance U (fun l => (α (Fin.castAdd n l), x (Fin.castAdd n l)))
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D (g j)).value l v
    let C (z : X) := jetKernelOneStepCovariance G
      (fun l => (α (Fin.castAdd n l), z.val (Fin.castAdd n l)))
    let planar (z : X) := (factor * ∏ i, child i (fun l => z.val ((d.family.words i).get l))) *
      renormalizedVertexBBFChannel d.family (C z) h.1.val h.2.val
    let atom (part : HmsosSampledShellWindingPart) (z : X) (δ : Image) :=
      hmsosSampledShell_seedWindingTaylorHistory Γ D g H V δ₀ τ j ρ cg d h e owner part
        (fun l => (α l, z.val l)) δ
    Summable (fun z => ‖planar z‖) ∧
    Summable (fun z => ‖atom .principal z zeroImage‖) ∧
    Summable (fun p : X × Image => ‖atom .long p.1 p.2‖) ∧
      (factor * ∏ i, value i) * renormalizedVertexBBFChannel d.family J h.1.val h.2.val -
          (∑' z, planar z) =
        (∑' z, atom .principal z zeroImage) + ∑' p : X × Image, atom .long p.1 p.2 := by
  intro role q n α x hBlack hWhite pivot base hb value pins root s child Y
    hTranslate hChild hVal X Image zeroImage factor U J G C planar atom
  have hRoot : root ∈ pins := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  let I (M : Matrix (Fin q) (Fin q) ℂ) :=
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
  let row (z : X) (δ : Image) (v : ℂ) :=
    let ends := ∏ i, child i (fun l => z.val ((d.family.words i).get l) - (δ.val i).val)
    (factor * sourceRGWickHistorySign d.family h * ends) *
      (contractionCovarianceProduct (C z) h.2.val * v)
  have hSlot (z : X) :
      jetKernelOneStepCovariance U
          (fun l => (α (Fin.castAdd n l), (z.val (Fin.castAdd n l) : Q[Γ]))) = J :=
    congrArg (jetKernelOneStepCovariance U) (funext fun i => Prod.ext rfl (z.property _))
  have hEnds (i : Fin (r + 1)) (z : X) :
      (fun l => z.val ((d.family.words i).get l) - (zeroImage.val i).val) =
        fun l => z.val ((d.family.words i).get l) := by
    funext l
    exact sub_zero _
  have hP (z : X) : row z zeroImage (I (C z)) = planar z := by
    simp only [row, hEnds, planar, renormalizedVertexBBFChannel, sourceRGWickHistorySign, I]
    ac_rfl
  have hPrin (z : X) : row z zeroImage (I J - I (C z)) = atom .principal z zeroImage := by
    simp only [row, hEnds, atom, hmsosSampledShell_seedWindingTaylorHistory]
    have hSlot' := hSlot z
    dsimp only [U] at hSlot'
    rw [hSlot']
  have hLong (p : X × Image) :
      (if ∃ i ∈ pins, p.2.val i ≠ 0 then row p.1 p.2 (I J) else 0) = atom .long p.1 p.2 := by
    unfold atom hmsosSampledShell_seedWindingTaylorHistory
    dsimp only
    have hSlot' := hSlot p.1
    dsimp only [U] at hSlot'
    rw [hSlot']
  obtain ⟨hAbsP, hAbsPrin, hAbsLong, he⟩ :=
    hmsosSampledShell_vacuumUnitAllocation_split_of_childLifts Γ τ hτ D j κ c₁ cΓ cg (g j)
      hm hg hcost hc d.vacuum d.family h pins root hRoot pivot α x hBlack hWhite base hb
      child hTranslate factor value hChild hVal
  refine ⟨hAbsP.congr (fun z => congrArg norm (hP z)),
    hAbsPrin.congr (fun z => congrArg norm (hPrin z)),
    hAbsLong.congr (fun z => congrArg norm (hLong z)), ?_⟩
  rw [← tsum_congr hP, ← tsum_congr hPrin, ← tsum_congr hLong]
  exact he

end TiltedIsing.Impl.RG

