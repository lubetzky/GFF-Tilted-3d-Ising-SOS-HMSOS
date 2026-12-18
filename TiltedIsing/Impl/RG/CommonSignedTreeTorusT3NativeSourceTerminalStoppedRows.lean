-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalPreparedStatementD2
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalActiveChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalActivePrepared

/-! # Active terminal rows from the stopped chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sourcedJetChartPolynomial_eq_balancedEvenSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ}
    (e : Fin m → Q[Γ]) (κ ρ s : ℝ) (v : SourcedJetChart Γ)
    (ψ : JetLeg → Q[Γ] → GeneratorSpace d)
    (hOdd : ∀ n a x, ¬ Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ s v n a x = 0)
    (hBal : ∀ n a x, ¬ InfraredBalancedLabels (fun j => (a j).1) →
      sourcedJetChartDecode Γ e 2 κ ρ s v n a x = 0) :
    sourcedJetChartPolynomial Γ e κ ρ s (2 * d) ψ v =
      ∑ k : Fin d, ∑ i : SourcedTerminalBalancedRow Γ k.val,
        (sourcedJetChartDecode Γ e 2 κ ρ s v (2 * k.val) i.val.1 i.val.2 /
          ((2 * k.val + 2).factorial : ℂ)) •
          ExteriorAlgebra.ιMulti ℂ (2 * k.val + 2) (fun j => ψ (i.val.1 j) (i.val.2 j)) := by
  classical
  let term (n : ℕ) (p : (Fin (n + 2) → JetLeg) × (Fin (n + 2) → Q[Γ])) :=
    (sourcedJetChartDecode Γ e 2 κ ρ s v n p.1 p.2 / ((n + 2).factorial : ℂ)) •
      ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => ψ (p.1 j) (p.2 j))
  let degree (n : ℕ) := ∑ p, term n p
  have hAll : sourcedJetChartPolynomial Γ e κ ρ s (2 * d) ψ v =
      ∑ n : Fin (2 * d), degree n.val := by
    change (∑ n : Fin (2 * d), ∑ a, ∑ x, term n.val (a, x)) = _
    exact Finset.sum_congr rfl fun n _ => (Fintype.sum_prod_type (term n.val)).symm
  have hEven : (∑ n : Fin (2 * d), degree n.val) = ∑ k : Fin d, degree (2 * k.val) := by
    let f (k : Fin d) : Fin (2 * d) := ⟨2 * k.val, by omega⟩
    have hf : Function.Injective f := by
      intro k l h
      have hv := congrArg Fin.val h
      exact Fin.ext (by change 2 * k.val = 2 * l.val at hv; omega)
    change (∑ n : Fin (2 * d), degree n.val) = ∑ k : Fin d, degree (f k).val
    have hImage :
        (∑ n ∈ Finset.univ.image f, degree n.val) = ∑ k : Fin d, degree (f k).val :=
      Finset.sum_image (f := fun n : Fin (2 * d) => degree n.val) (fun a _ b _ h => hf h)
    rw [← hImage]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro n _ hn
    have ho : ¬ Even (n.val + 2) := by
      intro he
      obtain ⟨l, hl⟩ := he
      have hk : l - 1 < d := by omega
      exact hn (Finset.mem_image.mpr ⟨⟨l - 1, hk⟩, Finset.mem_univ _, Fin.ext (by
        change 2 * (l - 1) = n.val
        omega)⟩)
    exact Finset.sum_eq_zero fun p _ => by simp [term, hOdd n.val p.1 p.2 ho]
  rw [hAll, hEven]
  apply Finset.sum_congr rfl
  intro k _
  let good (p : (Fin (2 * k.val + 2) → JetLeg) × (Fin (2 * k.val + 2) → Q[Γ])) :=
    InfraredBalancedLabels (fun j => (p.1 j).1)
  change (∑ p, term (2 * k.val) p) = ∑ p : {p // good p}, term (2 * k.val) p.val
  rw [← Fintype.sum_subtype_add_sum_subtype good (term (2 * k.val))]
  have hZero : (∑ p : {p // ¬ good p}, term (2 * k.val) p.val) = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [term, hBal _ _ _ p.property]
  rw [hZero, add_zero]

/-- Uniform balanced rows for the D2 active-mode test, from the stopped
prepared chart on the same source disc (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem physicalT3_nativeTerminalPreparedRows_of_stoppedChart
    (b' : ℕ) (κ ρ C : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (J : ℕ) (r : ℝ),
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell J
    let ψ l x := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
      (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
    let regular := ExteriorAlgebra.map (G.projection D J)
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      ∃ (m : ℕ) (e : Fin m → Q[Γ]) (v : SourcedJetChart Γ),
      ‖v‖ ≤ C * s ^ (-(3 / 2 : ℝ)) ∧
      (∀ n a x, ¬Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ s v n a x = 0) ∧
      (∀ n a x, ¬InfraredBalancedLabels (fun j => (a j).1) →
        sourcedJetChartDecode Γ e 2 κ ρ s v n a x = 0) ∧
      regular (physicalT3NativeRegularPrepared G A u (UV X) J -
        physicalT3NativeRegularPrepared G A u (UV 0) J) =
        regular (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) ψ v)) →
    PhysicalT3NativeTerminalPreparedRows G A u UV J b' r B := by
  classical
  obtain ⟨B, hB, hRows⟩ := sourcedTerminal_project_rows_D2_of_chart b' ρ C hρ hC
  refine ⟨B, hB, ?_⟩
  intro T G A u E UV J r D Γ s ψ regular hCharts X hX m I hm hSupport
  obtain ⟨p, e, v, hMass, hOdd, hBalance, hRead⟩ := hCharts X hX
  let diff := physicalT3NativeRegularPrepared G A u (UV X) J -
    physicalT3NativeRegularPrepared G A u (UV 0) J
  let poly := sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) ψ v
  let K := sourcedJetChartDecode Γ e 2 κ ρ s v
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hRead' := physicalT3_nativeTerminalActivePrepared_eq_of_regularReadout
    G A u (UV 0) (UV X) poly J I hSupport (by rw [← map_sub]; exact hRead)
  have hPoly := sourcedJetChartPolynomial_eq_balancedEvenSum Γ e κ ρ s v ψ hOdd hBalance
  have h := hRows Γ e κ s hκ hs v hMass I hm diff ψ
    (hRead'.trans (congrArg (ExteriorAlgebra.map
      (finiteVolumeActiveModeProjection (Finset.univ.image I))) hPoly))
  refine ⟨fun k => SourcedTerminalBalancedRow Γ k.val, inferInstance,
    fun k i => K (2 * k.val) i.val.1 i.val.2 / ((2 * k.val + 2).factorial : ℂ),
    fun _ i j => (i.val.1 j, i.val.2 j), fun _ i => i.property, h.1, h.2⟩

end TiltedIsing.Impl.RG.Packet3
