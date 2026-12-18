-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalChartIdentity

/-! # Common periodized inputs for the physical selection sum -/

public section

open Classical

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A positive scale and degree weight make the decoded rows determine the chart. -/
theorem sourcedJetChartDecode_injective (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    Function.Injective (sourcedJetChartDecode Γ e σ κ ρ s) := by
  intro u v huv
  apply Subtype.ext
  funext i
  obtain ⟨n, a, x⟩ := i
  have h := congrFun (congrFun (congrFun huv n) a) x
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr
    (sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs ⟨n, a, x⟩).ne')).mp h

/-- The selected comparison uses any common incoming chart with the physical
periodized rows. The choice of chart is therefore independent of the selection. -/
theorem JetKernelOneStepColorDatum.physicalChart_sub_eq_mixedScore_of_decoded_rows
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
    ∀ (v : Fin (r + 1) → SourcedJetChart Γ),
    (∀ i, m i ≠ 0 → sourcedJetChartDecode Γ (fun j => (e i j : Q[Γ])) 2 κIn ρ s (v i) =
        fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            (F i) n a x) →
    let U := fun i => (V i).periodizedChart Γ phase hphase κIn ρ s hκIn hρ hs (hV i)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let P (α : Fin d.external → JetLeg) (x : Fin d.external → Q[Γ]) :=
      ∑' y : {y : Fin d.external → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction d.family G K α y.val
    let child i := if m i = 0 then SourcedBBFChild.bulk (U i)
        else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (v i)
    let Kq i := (child i).kernel τ κIn s (d.degree i) (d.color i) (d.length i)
    let C := sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ hs ζ
        (r := r) (q := d.pairs) d.nonconstant
    sourcedBBFRescaledDatumChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ hs ζ
        d.nonconstant d.family J Kq - C P =
        d.mixedScoreChart Γ eOut D k g θ κ ρ cg hρ ζ V F root m := by
  intro s hs τ χ phase hV hphase hF v hv U K G J P child Kq C
  obtain ⟨w, hw, h⟩ := d.physicalChart_sub_eq_mixedScore_of_norm Γ D k g θ hθ
    κ κIn ρ c₁ cΓ cg hκIn hρ ζ hg hcg V m e F root hroot eOut hV hphase hF
  have hchild (i : Fin (r + 1)) : child i =
      (if m i = 0 then SourcedBBFChild.bulk (U i)
       else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (w i)) := by
    dsimp only [child]
    split_ifs with hi
    · rfl
    · rw [sourcedJetChartDecode_injective Γ (fun j => (e i j : Q[Γ])) 2 κIn ρ s hρ hs
        ((hv i hi).trans (hw i hi).symm)]
  have hKq : Kq = fun i =>
      (if m i = 0 then SourcedBBFChild.bulk (U i)
       else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (w i)).kernel
       τ κIn s (d.degree i) (d.color i) (d.length i) := by
    funext i
    dsimp only [Kq]
    rw [hchild i]
  change sourcedBBFRescaledDatumChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ hs ζ
    d.nonconstant d.family J Kq - C P = _
  rw [hKq]
  exact h

end TiltedIsing.Impl.RG
