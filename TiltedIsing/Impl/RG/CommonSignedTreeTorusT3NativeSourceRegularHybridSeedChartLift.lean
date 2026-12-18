-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedCoefficientLift
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumMeasuredCoefficient
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCoefficientFibreSum
import all TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumMeasuredTaylor
import Mathlib.Tactic

/-! # The seed coefficient lift on the relative periodized chart

Seed version of `HmsosFiniteSourceCertificate.vacuumMeasuredCoefficientLiftAt_of_chart`:
at the relative periodized chart of the source-free input and the seed site word
`hmsosSampledShell_seedSiteWord`, the seed measured coefficient lift
`HmsosSampledSeedVacuumMeasuredCoefficientLiftAt` holds, given

* the structural seed facts `h0` (vanishing at zero source) and `hext` (compatibility
  with extension of the edge support);
* `hMarked`, the marked-allocation reserve `HmsosSampledSeedMarkedAllocationAt`;
* `hSeries`: every entry of the evolved field difference at shell `j` has a power
  series at zero source (canonical: the `hSeries` field of the certificate point);
* `hAbs`: absolute summability over running vacuum indices of each Taylor readout of the
  running vacuum terms (a premise of the canonical theorem as well);
* the shell data `hs`, `hU`, `hGauge`, `hRadius`, `hShell` (premises of the canonical
  theorem as well).

The analyticity of the site words (`hWord` of the table assembly) follows from `hMarked`
(`hmsosSampledShell_seedSiteWord_analyticAt`).
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer Grassmann Dimers Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem seedCoefficient_shellPairing_eq
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ) :
    (sourceRGPairing D g j).value = (sourceRGShellPairing D (g j)).value := by
  unfold sourceRGPairing sourceRGShellPairing
  rfl

/-- Every seed site word is analytic at zero source: it is the marked fibre sum of the
reserve with the unit leg phase. -/
theorem hmsosSampledShell_seedSiteWord_analyticAt
    (Γ : AddSubgroup (ℤ × ℤ)) (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1) (j : ℕ) {E : Finset CoefficientRgEdge}
    (hMarked : HmsosSampledSeedMarkedAllocationAt Γ D g H V δ₀ j E) {d : ℕ}
    (q : HmsosSampledShellAbsoluteWord Γ d) :
    AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E => hmsosSampledShell_seedSiteWord Γ D g H V δ₀
      (finiteVolumeBBFFlavorTwist D.shell.p θ) j A q) 0 := by
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  let n := 2 * (q.1.val + 1)
  have hn : 2 ≤ n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  let α (i : Fin n) := (q.2 i).1
  let x (i : Fin n) := (q.2 i).2
  let χ (l : JetLeg) := if l.1.val % 2 = 0 then (τ (infraredLabelFlavor l.1))⁻¹
    else τ (infraredLabelFlavor l.1)
  let phase (z : Fin n → ℤ × ℤ) := ∏ l, χ (α l) (z l)
  have hPhase (z : {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}) : ‖phase z.val‖ ≤ 1 := by
    unfold phase
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro l _
    unfold χ
    split
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · rw [hτ]
  obtain ⟨hp, -⟩ := hMarked ⟨n, hn⟩ α x (fun z => phase z.val) hPhase
  refine hp.congr (Filter.Eventually.of_forall fun A => ?_)
  beta_reduce
  unfold hmsosSampledShell_seedSiteWord hmsosSampledShell_absolutePeriodization
  rw [← tsum_mul_left]
  exact tsum_congr fun z => by
    change (phase z.val * (n.factorial : ℂ)⁻¹) *
        sourceRGSourceFieldDifference D g H V (δ₀ E) j A n α z.val =
      (n.factorial : ℂ)⁻¹ * (sourceRGSourceFieldDifference D g H V (δ₀ E) j A n α z.val *
        phase z.val)
    ring

/-- **Seed coefficient lift** (seed version of
`HmsosFiniteSourceCertificate.vacuumMeasuredCoefficientLiftAt_of_chart`). -/
theorem hmsosSampledShell_seedCoefficientLift_of_chart
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0)
    (hext : ∀ {S E : Finset CoefficientRgEdge} (_ : S ⊆ E) (A : CoefficientRgFiniteSource S),
      δ₀ E (coefficientRgSourceExtendTo S E A) = δ₀ S A)
    (j d : ℕ) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ kShell c₁ cΓ cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cg) (hcost : cΓ ≤ cg)
    (E : Finset CoefficientRgEdge) (hMarked : HmsosSampledSeedMarkedAllocationAt Γ D g H V δ₀ j E)
    (hSeries : ∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun A => sourceRGSourceFieldDifference D g H V (δ₀ E) j A n α x) p 0 R) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let gauge (k : ℕ) (a : Fin (k + 2) → JetLeg) (l : Fin (k + 1)) :=
      (χ (a l.succ)).compAddMonoidHom Γ.subtype
    ∀ (hs : 0 < s) (hU : U.FiniteAt κ ρ s) (hGauge : ∀ k a l z, ‖gauge k a l z‖ = 1),
    jetWickAdaptedRadius D j < Real.pi → SourceRGShellBounds D j kShell c₁ cΓ (g j) →
    (∀ (l : ℕ) (e : Fin (l + 1) → E), Summable (fun z : SourceRGRunningVacuumIndex =>
      ‖coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm D g H V (δ₀ E) j A z) e‖)) →
    let chart := U.periodizedChart Γ gauge hGauge κ ρ s hκ hρ hs hU
    let P (A : CoefficientRgFiniteSource E) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledShell_seedSiteWord Γ D g H V δ₀ τ j A q
    HmsosSampledSeedVacuumMeasuredCoefficientLiftAt Γ D g H V δ₀ τ j d κ ρ cg chart P := by
  intro τ s U χ gauge hs hU hGauge hRadius hShell hAbs chart P
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hP (q : HmsosSampledShellAbsoluteWord Γ d) : AnalyticAt ℂ (fun A => P A q) 0 :=
    hmsosSampledShell_seedSiteWord_analyticAt Γ D g H V δ₀ θ hθ j hMarked q
  intro r p t' native m e
  let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
  let t := hmsosSampledShell_vacuumRetainedDatum (Nat.succ_pos r) p
  have ht : t' = t := hmsosSampledShell_vacuumRetainedIndexEquiv_data (Nat.succ_pos r) p
  let role := jetKernelOneStepInputRole t.selection
    (fun i l => jetKernelOneStepColorRepresentative (t.color i l))
  let q := firstTreeRoleCount role .fastBlack
  let n := firstTreeRoleCount role .external
  let Y := (i : Fin (r + 1)) → Fin (2 * ((p.1 i).val + 1)) → JetLeg × Q[Γ]
  let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
  let L := Fin (q + q + n) → JetLeg × Q[Γ]
  let F : Y ≃ L := hmsosSampledShell_vacuumOccurrenceWords t (JetLeg × Q[Γ])
  let quotient (z : Z) : L := fun l => ((z l).1, ((z l).2 : Q[Γ]))
  let project (z : Z) : Y := F.symm (quotient z)
  let keep (y : Y) := ∀ i l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l
  let A := Fin (m + 1) → Fin (r + 1)
  let I := JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex
  let c := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
  let labels (o : A) (i : Fin (r + 1)) := (Fintype.equivFin {l : Fin (m + 1) // o l = i}).symm
  let pins (o : A) := Finset.univ.image o
  let Image (o : A) := {d : Fin (r + 1) → Γ // d (o 0) = 0 ∧ ∀ i ∉ pins o, d i = 0}
  let mult (o : A) := (∏ i, ((Fintype.card {l : Fin (m + 1) // o l = i}).factorial : ℂ)) /
    ((m + 1).factorial : ℂ)
  let child (o : A) (i : Fin (r + 1)) :=
    hmsosSampledShell_planarVacuumChild τ ρ s
      (fun a x => sourceRGSeedMixedRunningChild D g H V δ₀ j (t.mask i) a x
        (fun l => (e (labels o i l).val).val))
  let value (y : Y) (o : A) (i : Fin (r + 1)) :=
    coefficientRgSourceTaylorReadout (fun a =>
      (hmsosSampledFiniteMixedWeight Γ s ρ ⟨p.1 i, y i⟩ : ℂ) *
        (hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s chart 0 (false, ⟨p.1 i, y i⟩) +
          P a ⟨p.1 i, y i⟩)) (fun l => e (labels o i l).val)
  let G := fun l v : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
    jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D (g j)).value l v
  let measured (y : Y) (o : A) (i : I) :=
    if keep y then
      let C := jetKernelOneStepCovariance u (F y ∘ Fin.castAdd n)
      (c * ∏ l, value y o l) * renormalizedVertexBBFChannel t.family C i.1.val i.2.val
    else 0
  let planar (o : A) (i : I) (z : Z) :=
    let C := jetKernelOneStepCovariance G (z ∘ Fin.castAdd n)
    (c * ∏ k, child o k (fun l => (z ((t.family.words k).get l)).1)
      (fun l => (z ((t.family.words k).get l)).2)) *
      renormalizedVertexBBFChannel t.family C i.1.val i.2.val
  let atom (o : A) (i : I) :=
    hmsosSampledShell_seedWindingTaylorHistory Γ D g H V δ₀ τ j ρ cg t i (Subtype.val ∘ e) o
  let principal (o : A) (i : I) (z : Z) := atom o i .principal z ⟨0, rfl, fun _ _ => rfl⟩
  let long (o : A) (i : I) (z : Z × Image o) := atom o i .long z.1 z.2
  have hMeasured : coefficientRgSourceTaylorReadout
      (hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg chart P) e =
      ∑ y, ∑ o, mult o * ∑ i, measured y o i := by
    refine (hmsosSampledShell_measuredVacuumTaylor_eq_allocations Γ τ p u κ ρ s cg chart P hP e).trans ?_
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : keep y
    · have hy' : ∀ i l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l := hy
      simp only [measured, ite_eq_left hy, ite_eq_left hy', Finset.mul_sum]
      rfl
    · have hy' : ¬ ∀ i l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l := hy
      simp only [measured, ite_eq_right hy, ite_eq_right hy', Finset.sum_const_zero, mul_zero]
  have hNative : (∑' v : HmsosSampledVacuumColourPositions t,
      coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm D g H V (δ₀ E) j A ⟨r, t, v⟩) e) =
        ∑' z : Z, ∑ o, mult o * ∑ i, planar o i z := by
    let MS := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty
    let X := Fin (q + q) → JetLeg × (ℤ × ℤ)
    let emb (v : MS × X) : SourceRGRunningVacuumIndex := ⟨r, t, v.1, v.2⟩
    have hEmb : Function.Injective emb := by
      intro v v' hh
      have hp := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
      have hq := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
      exact Prod.ext (Sigma.mk.inj_iff.mp hq).1 (eq_of_heq (Sigma.mk.inj_iff.mp hq).2)
    let eqv : HmsosSampledVacuumColourPositions t ≃ MS × X := Equiv.sigmaEquivProd _ _
    let f (v : SourceRGRunningVacuumIndex) := coefficientRgSourceTaylorReadout
      (fun a => sourceRGRunningVacuumTerm D g H V (δ₀ E) j a v) e
    have hAbs' : Summable (fun v : MS × X => ‖f (emb v)‖) :=
      Summable.comp_injective (f := fun z : SourceRGRunningVacuumIndex => ‖f z‖) (hAbs m e) hEmb
    calc
      _ = ∑' v : MS × X, f (emb v) :=
        (eqv.symm.tsum_eq (fun v : HmsosSampledVacuumColourPositions t => f ⟨r, t, v⟩)).symm
      _ = _ := by
        have hs := hmsosSampledShell_seedNativeVacuumTsum_eq_allocations D g H V δ₀ h0 hext τ j
          hρ hc t e hSeries hAbs'
        simpa only [seedCoefficient_shellPairing_eq] using hs
  have hSplit := hmsosSampledShell_vacuumSum_eq_planar_principal_long
    project Image mult measured planar principal long
  have hFibres := hmsosSampledShell_seedCoefficientChartFibre D g H V δ₀ h0 j d Γ θ hθ
    κ ρ kShell c₁ cΓ cg hκ hρ hc hcost E hMarked hs hU hGauge hRadius hShell r m p e
  have hAll := hSplit hFibres
  dsimp only [native]
  rw [ht]
  rw [hMeasured, hNative, hAll]
  unfold hmsosSampledShell_seedWindingTaylorColour
  rfl

end TiltedIsing.Impl.RG

