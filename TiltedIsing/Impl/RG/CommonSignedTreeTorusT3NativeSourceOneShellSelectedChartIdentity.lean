-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellScoreChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSelectedIdentity
import Mathlib.Tactic

/-! # From the signed mixed identity to the receiving chart -/

public section

open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- On a quotient word fibre the torus covariance depends only on
the internal quotient occurrences. -/
private theorem mixedScore_covariance_of_fibre
    (Γ : AddSubgroup (ℤ × ℤ)) {p n : ℕ}
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (z : Fin (p + p) → JetLeg × Q[Γ]) (u : Fin n → JetLeg × Q[Γ])
    (v : SourcedWordFiber Γ (Fin.append z u)) :
    jetKernelOneStepCovariance J (fun j => ((v.val (Fin.castAdd n j)).1,
        ((v.val (Fin.castAdd n j)).2 : Q[Γ]))) = jetKernelOneStepCovariance J z := by
  congr 1
  funext i
  simpa only [Function.comp_apply, Fin.append_left] using
    congrFun v.property (Fin.castAdd n i)

/-- The actual selected torus row and its gauged planar periodization
give the signed score in the same half-scale receiving chart. -/
theorem JetKernelOneStepColorDatum.mixedDatumChart_sub_periodized_eq_score_of_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (D : AdaptedInfraredCutoffData)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (k : ℕ) (κ ρ c₁ cΓ cGram : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hm : jetWickAdaptedRadius D k < Real.pi)
    (hg : SourceRGShellBounds D k κ c₁ cΓ g) (hcost : cΓ ≤ cGram)
    (V : Fin (r + 1) → JetKernel D.shell.p)
    (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (F : Fin (r + 1) → PlanarSourcedJetRows) (v : Fin (r + 1) → SourcedJetChart Γ)
    (root : Fin (r + 1)) (hroot : m root ≠ 0)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (heven : ∀ i, Even (d.family.words i).length)
    {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ) (κOut : ℝ) (ζ : ℂ) :
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ (hV : ∀ i, (V i).FiniteAt κ ρ s) (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1),
    (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 κ ρ s < ⊤) →
    (∀ i, m i ≠ 0 → sourcedJetChartDecode Γ (fun j => (e i j : Q[Γ])) 2 κ ρ s (v i) = fun n a x =>
      (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
        planarSourcedPeriodization Γ
          (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype) (F i) n a x) →
    let U := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let child i := if m i = 0 then SourcedBBFChild.bulk (U i)
      else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (v i)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let Kq i := (child i).kernel τ κ s (d.degree i) (d.color i) (d.length i)
    let G (l b : JetLeg × (ℤ × ℤ)) := τ (infraredLabelFlavor l.1.1) (l.2 - b.2) *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, l.2 - b.2) (b.1, 0)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (Summable (fun y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) =>
      ∑ h, sourcedLiftedHistoryMass d.family h G K e κ s y)) →
    let C := sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κOut ρ s cGram hρ hs ζ
      (r := r) (q := d.pairs) d.nonconstant
    C (jetKernelOneStepNormalizedContraction d.family J Kq) -
      C (fun α x => ∑' y : {y : Fin d.external → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction d.family G K α y.val) =
      C (fun α x => jetKernelOneStepDatumNormalization d.family *
        ∑ z : Fin (d.pairs + d.pairs) → JetLeg × Q[Γ],
          ∑' y : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
            sourcedMixedWordScore Γ d.family K G root m
              (jetKernelOneStepCovariance J (fun j => ((y.val (Fin.castAdd d.external j)).1,
                ((y.val (Fin.castAdd d.external j)).2 : Q[Γ])))) y.val) := by
  intro s hs τ χ phase hV hphase hF hv U child K Kq G J hmass C
  change C _ - C _ = C _
  dsimp only [C]
  rw [sourcedBBFRescaledRowChart_sub]
  apply congrArg (sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κOut ρ s cGram
    hρ hs ζ (r := r) (q := d.pairs) d.nonconstant)
  funext α x
  refine (d.mixedDatum_sub_periodized_eq_scoreSum_of_mass Γ D θ hθ k κ ρ c₁ cΓ cGram
    hκ hρ g hm hg hcost V m e F v root hroot pivot heven α x hV hphase hF hv hmass).trans ?_
  apply congrArg (fun z : ℂ => jetKernelOneStepDatumNormalization d.family * z)
  apply Finset.sum_congr rfl
  intro z _
  apply tsum_congr
  intro y
  exact congrArg (fun L => sourcedMixedWordScore Γ (q := d.pairs) d.family K G root m L y.val)
    (mixedScore_covariance_of_fibre Γ J z (fun i => (α i, x i)) y).symm

end TiltedIsing.Impl.RG
