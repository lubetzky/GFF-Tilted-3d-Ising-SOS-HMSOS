-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalSelection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSelectedChartIdentity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorSum
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import Mathlib.Tactic

/-! # Physical chart identity with convergent lifted histories -/

public section

open Classical
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The normalized selected torus contraction is placed by the same
absolute chart encoder used for the mixed score. -/
theorem sourcedBBFRescaledRowChart_normalizedContraction
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    {r q n : ℕ} (hn : 2 ≤ n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    sourcedBBFRescaledRowChart Γ e κ ρ s cg hρ hs ζ (r := r) (q := q) hn
      (jetKernelOneStepNormalizedContraction a g K) =
      sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ hn a g K := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n => rfl

/-- The physical selected chart difference is the mixed score. The
periodized sourced input witness is reconstructed from its actual rows.
Absolute convergence of the planar histories follows from the physical
lifted line estimate and the same anchor masses used in the norm bound. -/
theorem JetKernelOneStepColorDatum.physicalChart_sub_eq_mixedScore_of_norm
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ κIn ρ c₁ cΓ cg : ℝ) (hκIn : 0 ≤ κIn) (hρ : 0 < ρ) (ζ : ℂ)
    (hg : SourceRGShellBounds D k κIn c₁ cΓ g) (hcg : cΓ ≤ cg)
    (V : Fin (r + 1) → JetKernel D.shell.p)
    (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (F : Fin (r + 1) → PlanarSourcedJetRows) (root : Fin (r + 1)) (hroot : 0 < m root)
    {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ) :
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ (hV : ∀ i, (V i).FiniteAt κIn ρ s) (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1),
    (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 κIn ρ s < ⊤) →
    let U := fun i => (V i).periodizedChart Γ phase hphase κIn ρ s hκIn hρ hs (hV i)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let P (α : Fin d.external → JetLeg) (x : Fin d.external → Q[Γ]) :=
      ∑' y : {y : Fin d.external → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction d.family G K α y.val
    ∃ v : Fin (r + 1) → SourcedJetChart Γ,
      (∀ i, m i ≠ 0 → sourcedJetChartDecode Γ (fun j => (e i j : Q[Γ])) 2 κIn ρ s (v i) =
        fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            (F i) n a x) ∧
      let child i := if m i = 0 then SourcedBBFChild.bulk (U i)
        else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (v i)
      let Kq i := (child i).kernel τ κIn s (d.degree i) (d.color i) (d.length i)
      let C := sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ hs ζ
        (r := r) (q := d.pairs) d.nonconstant
      sourcedBBFRescaledDatumChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ hs ζ
        d.nonconstant d.family J Kq - C P =
        d.mixedScoreChart Γ eOut D k g θ κ ρ cg hρ ζ V F root m := by
  intro s hs τ χ phase hV hphase hF U K G J P
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hχ (a : JetLeg) (y : ℤ × ℤ) : ‖χ a y‖ = 1 := by
    dsimp only [χ]
    split_ifs
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  let pivot (i : Fin (r + 1)) : Fin (d.family.words i).length :=
    Fin.cast (d.length i).symm ⟨0, by omega⟩
  have hv (i : Fin (r + 1)) : ∃ z : SourcedJetChart Γ, m i ≠ 0 →
      sourcedJetChartDecode Γ (fun j => (e i j : Q[Γ])) 2 κIn ρ s z =
        fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            (F i) n a x := by
    by_cases hi : m i = 0
    · exact ⟨0, fun h => (h hi).elim⟩
    · obtain ⟨z, hz, _⟩ := sourcedJetChart_of_gauged_periodization Γ (e i) (F i) χ hχ
        2 κIn ρ s hκIn hρ hs (hF i hi)
      exact ⟨z, fun _ => hz⟩
  choose v hv using hv
  refine ⟨v, hv, ?_⟩
  obtain ⟨S⟩ := hg.1.2
  have hcost : 0 < cg := S.gram_pos.trans_le hcg
  have hlam : 0 ≤ c₁ / cg := div_nonneg S.line_pos.le hcost.le
  have hline := lastMode_liftedShellLine_of_sourceBounds hg hcost τ hτ
  have hGt (t : ℤ × ℤ) (l b : JetLeg × (ℤ × ℤ)) :
      G (l.1, l.2 + t) (b.1, b.2 + t) = G l b := by
    simp only [G, finiteVolumeBBFLiftedUnitPairing, add_sub_add_right_eq_sub]
  obtain ⟨hMass, _, hdom, hRoot, _⟩ := d.mixedAnchor_profiles_of_norm Γ θ hθ
    κIn ρ s hρ hs V hV m e F hF d.even root hroot pivot
  have hmass := (sourcedLiftedHistoryMass_sum_le d.family root pivot G hGt K e κIn s (c₁ / cg) hs hlam
    (fun l b => (hline l b).1) (fun l b => (hline l b).2) _ _
    (fun i _ => hdom i) (fun i _ => (hMass i).summable) (fun i _ => (hMass i).tsum_eq.le)
    hRoot.summable hRoot.tsum_eq.le).1
  have hwick : jetWickAdaptedRadius D k < Real.pi := by
    unfold jetWickAdaptedRadius
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (lastMode_outerShell_chartRadius_lt_pi D k)
    change 2 * s ≤ 4 * s
    linarith only [hs]
  intro child Kq C
  calc
    _ = C (jetKernelOneStepNormalizedContraction d.family J Kq) - C P :=
      congrArg (fun W : SourcedJetChart Γ => W - C P)
        (sourcedBBFRescaledRowChart_normalizedContraction Γ (fun i => (eOut i : Q[Γ]))
          κ ρ s cg hρ hs ζ d.nonconstant d.family J Kq).symm
    _ = _ := d.mixedDatumChart_sub_periodized_eq_score_of_mass Γ D θ hθ k κIn ρ c₁ cΓ cg hκIn hρ
      g hwick hg hcg V m e F v root hroot.ne' pivot (fun i => (d.length i).symm ▸ d.even i)
      eOut κ ζ hV hphase hF hv hmass

end TiltedIsing.Impl.RG
