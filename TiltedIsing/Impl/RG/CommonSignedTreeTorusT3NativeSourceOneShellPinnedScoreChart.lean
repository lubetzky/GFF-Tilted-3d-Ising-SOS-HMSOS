-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalColorChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedPhysicalResidual
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSelectedPinnedShift
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSourceLocality
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic

/-! # Uniform comparison on a selected sourced colour chart

The Gram scale and both finite-size reserves are common to the admitted
adapted charts. The source support enters only through the torus threshold
used to separate nonzero child shifts (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Combine the uniform residual mass with the child-shift mass. -/
theorem sourceRGShellBounds_physicalMixedScoreChart_norm_le_of_pinnedNorm_uniform
    (H I lo κ c₁ cΓ a : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) :
    let b := (4 * H)⁻¹
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ 0 < factor ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (Krate Cp : ℝ), 0 ≤ Cp → κ + c + a * Real.sqrt (Real.sqrt 2) ≤ Krate →
      SourceRGShellBounds D k Krate c₁ cΓ g →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight Krate s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
        (ρ : ℝ) (hρ : 0 < ρ),
      ∀ (V : Fin (r + 1) → JetKernel D.shell.p), (∀ i, (V i).FiniteAt (κ + c) ρ s) →
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i, Even (d.degree i + 2)) →
      ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
        {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ), Set.range eOut ⊆ ⋃ i, Set.range (e i) →
      ∀ (lam : ℝ), (∀ i (j₁ : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ), γ ≠ 0 →
        lam ≤ ‖rgIntegerDisplacement (e i j₁ + γ.val - e root j₀)‖) →
      ∀ (ζ : ℂ), ζ ≠ 0 →
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
    let u (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
    let Nm i := if m i = 0 then (d.family.words i).length.factorial * d.inputMass V (κ + c) s u i
      else (d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm (e i) (F i) (κ + c) ρ s
          (d.color i) a x)).toReal
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let π (z : JetLeg × (ℤ × ℤ)) := (z.1, (z.2 : Q[Γ]))
    let U (α : Fin d.external → JetLeg) (y : Fin d.external → Q[Γ]) :=
      jetKernelOneStepDatumNormalization d.family * ∑ z : Fin (d.pairs + d.pairs) → JetLeg × Q[Γ],
        ∑' v : SourcedWordFiber Γ (Fin.append z (fun j => (α j, y j))),
          sourcedMixedWordScore Γ d.family K G root m
            (jetKernelOneStepCovariance J (fun j => π (v.val (Fin.castAdd d.external j)))) v.val
    let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
    let lineCost := (∏ _ ∈ pins, s ^ 2 * ((Cp / cg) * factor)) *
      ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, c₁ / cg
    let M := (Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
          Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * lineCost)
    let W := max (250 * (L * c₁ / cg)) 2 *
      Real.exp (-c * Real.sqrt (s * (b * (T.scale : ℝ) / (4 * Real.sqrt 2))))
    let B := Real.exp (-(c * Real.sqrt (s * lam)))
    ‖sourcedBBFRescaledRowChart Γ (fun i => (eOut i : (ℤ × ℤ) ⧸ Γ))
      κ ρ s cg hρ (div_pos D.shell.dStar.property (by positivity)) ζ
      (r := r) (q := d.pairs) d.nonconstant U‖ ≤
      ((4 / ((r + 1).factorial : ℝ) *
        ((5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))) ^ d.external *
        ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ^ (2 * d.pairs)) /
        ∏ i, ((d.family.words i).length.factorial : ℝ)) * (W * M + B * M) := by
  intro b cg
  obtain ⟨L, c, factor, hL, hc, hFactor, hres⟩ :=
    sourceRGShellBounds_physicalMixedResidualMass_le_of_pinnedNorm_uniform H I lo κ c₁ cΓ a
      hH hI hlo hκ hc₁ hcΓ ha
  obtain ⟨cost, Λ, hcost, hbase, hΛ, hcostEq, hΛEq, hbudget⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ
      (zero_lt_one.trans_le hH) hI hlo hc₁ hcΓ
  change cost = cg at hcostEq
  subst cost
  subst Λ
  refine ⟨L, c, factor, hL, hc, hFactor, ?_⟩
  intro D hD T hT k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ r d ρ hρ V hV m e F hF heven root hroot pivot m₀ eOut hOut
    lam hsep ζ hζ τ χ K u Nm G J π U pins lineCost M W B
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hwick : jetWickAdaptedRadius D k < Real.pi := by
    unfold jetWickAdaptedRadius
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (lastMode_outerShell_chartRadius_lt_pi D k)
    change 2 * s ≤ 4 * s
    linarith only [hs]
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  obtain ⟨hline, _, A, Q, hJ, hA, hQ⟩ :=
    hbudget T hT D hD k κ c hc.le g hwick hg τ hτ hstop
  obtain ⟨hFibre, hR, hRm⟩ := hres D hD T hT k g hstop hg Krate Cp hCp hRate hShell hPoint
    θ hθ d ρ hρ V hV m e F hF heven root hroot pivot eOut hOut
  have hGt (t : ℤ × ℤ) (l b : JetLeg × (ℤ × ℤ)) :
      G (l.1, l.2 + t) (b.1, b.2 + t) = G l b := by
    simp only [G, finiteVolumeBBFLiftedUnitPairing, add_sub_add_right_eq_sub]
  have hP : 0 ≤ (Cp / cg) * factor := mul_nonneg (div_nonneg hCp hcost.le) hFactor.le
  obtain ⟨hS, hSm⟩ := d.mixedChildShift_sum_le_of_pinnedNorm Γ θ hθ κ c ρ s lam
    ((Cp / cg) * factor) (c₁ / cg) hκ.le hc.le hρ hs hP hΛ.le V hV m e F hF heven root hroot pivot
    G hGt (fun l b => (hline l b).1) (fun l b => (hline l b).2) hFibre eOut hOut hsep
  obtain ⟨_, hRow, _, _, _⟩ := d.mixedAnchor_profiles_of_norm Γ θ hθ
    (κ + c) ρ s hρ hs V hV m e F hF heven root hroot pivot
  have hKs := sourcedShiftSlot_summable_of_pinned_anchor Γ d.family root pivot e K (κ + c) s hs hRow
  have hshift (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
      Summable (fun ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i =>
        ‖jetKernelOneStepInputProduct d.family K
          (sourcedChildShift Γ d.family (-(fun i => (ξ i).val)) v)‖) := by
    let a := d.family
    let lab i (j : Fin (a.words i).length) := (v ((a.words i).get j)).1
    let child i (j : Fin (a.words i).length) := (v ((a.words i).get j)).2
    let f (i : Fin (r + 1)) (γ : SourcedShiftSlot Γ root m i) :=
      ‖K i (lab i) (fun j => child i j - γ.val.val)‖
    have hf (i : Fin (r + 1)) : Summable (f i) :=
      (hKs i (lab i) (child i)).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun _ =>
          le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity)))
    have hprod := (jetKernelOneStep_dependent_product_rows f (fun i => ∑' γ, f i γ)
      (fun _ _ => norm_nonneg _) hf (fun _ => le_rfl)).1
    refine hprod.congr ?_
    intro ξ
    unfold jetKernelOneStepInputProduct
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    have ho (j : Fin (a.words i).length) : a.owner ((a.words i).get j) = i :=
      a.support i _ (List.get_mem _ _)
    dsimp only [a] at ho
    simp only [f, lab, child, a, sourcedChildShift, ho, Pi.neg_apply, AddSubgroup.coe_neg,
      sub_eq_add_neg]
  have h := sourcedBBFRescaledRowChart_mixedScore_norm_le_of_bounds Γ eOut κ ρ s cg hκ.le hρ hs
    hcost ζ hζ d.nonconstant d.external_even d.family K G J root m (W * M) (B * M)
    hshift (fun w h => sourcedResidualIntegral_le_one_of_gram Γ J A Q hJ hA hQ d.family h w)
    hR hS hRm hSm
  exact h

end TiltedIsing.Impl.RG
