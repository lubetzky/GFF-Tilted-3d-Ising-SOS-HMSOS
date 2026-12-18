-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarFullComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalColorChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellCappedPhysicalResidual
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSelectedPinnedShift
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSourceLocality
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellUniformLiftedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedConnectedSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedPlanarMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarConnectedTail
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridWindingFields

/-! # Physical sourced shell comparison with a capped spatial reserve

The rate chosen for the lifted residual comparison also serves the child
shifts, selection and colour sums, allocations, and connected orders.
The planar tail keeps its separate rate.
-/

public section

open Classical
open scoped InnerProductSpace ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Combine the uniform residual mass with the child-shift mass. -/
theorem sourceRGShellBounds_physicalMixedScoreChart_norm_le_of_pinnedNorm_uniform_of_rateCap
    (H I lo κ c₁ cΓ a cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hcap : 0 < cap) :
    let b := (4 * H)⁻¹
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ c ≤ cap ∧ 0 < factor ∧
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
  obtain ⟨L, c, factor, hL, hc, hcCap, hFactor, hres⟩ :=
    sourceRGShellBounds_physicalMixedResidualMass_le_of_pinnedNorm_uniform_of_rateCap H I lo κ c₁ cΓ a cap
      hH hI hlo hκ hc₁ hcΓ ha hcap
  obtain ⟨cost, Λ, hcost, hbase, hΛ, hcostEq, hΛEq, hbudget⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ
      (zero_lt_one.trans_le hH) hI hlo hc₁ hcΓ
  change cost = cg at hcostEq
  subst cost
  subst Λ
  refine ⟨L, c, factor, hL, hc, hcCap, hFactor, ?_⟩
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

/-- Sum the mixed scores over the selections and colour sectors. -/
theorem sourceRGShellBounds_physicalMixedSelection_sum_norm_le_of_pinnedNorm_uniform_of_rateCap
    (H I lo κ c₁ cΓ a cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hcap : 0 < cap) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ c ≤ cap ∧ 0 < factor ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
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
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {r : ℕ} (dg : Fin (r + 1) → ℕ) (V : Fin (r + 1) → JetKernel D.shell.p),
      (∀ i, (V i).FiniteAt (κ + c) ρ s) →
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i j, e i j ∈ sites) → ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ), Set.range eOut ⊆ ⋃ i, Set.range (e i) →
      let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
      let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
      let lineCost := (∏ _ ∈ pins, s ^ 2 * ((Cp / cg) * factor)) *
        ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, c₁ / cg
      let wR := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2))))
      let wS := Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let w := (wR + wS) * lineCost
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let M (i : Fin (r + 1)) := sourcedMixedPlanarColorMass (e i) (V i) (F i) (κ + c) ρ s (dg i)
      (∑ b : {b // b ∈ E}, ∑ S, ∑ a,
        ‖(jetKernelOneStepDatumOfFiber (by omega) dg b.val S a).mixedScoreChart Γ eOut D k g θ
          κ ρ cg hρ ζ V F root m‖) ≤
        w * (jetKernelOneStepCountedBranching (fun i => dg i + 2) A B 1 *
          ∏ i, ∑ a, M i a) := by
  intro cg
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left _ _)
  obtain ⟨L, c, factor, hL, hc, hcCap, hFactor, hselected⟩ :=
    sourceRGShellBounds_physicalMixedScoreChart_norm_le_of_pinnedNorm_uniform_of_rateCap H I lo κ c₁ cΓ a cap
      hH hI hlo hκ hc₁ hcΓ ha hcap
  refine ⟨L, c, factor, hL, hc, hcCap, hFactor, ?_⟩
  intro sites
  obtain ⟨N₀, hsites⟩ := sourcedChildShift_separation_on_large_tori sites H hH₀
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ r dg V hV m e F hF he root hroot m₀ eOut hOut
    E pins lineCost wR wS w A B M
  have hCost : 0 ≤ lineCost := mul_nonneg
    (Finset.prod_nonneg (fun _ _ => mul_nonneg (sq_nonneg s)
      (mul_nonneg (div_nonneg hCp hcg.le) hFactor.le)))
    (Finset.prod_nonneg (fun _ _ => div_nonneg hc₁.le hcg.le))
  refine sourcedMixedSelection_sum_norm_le_of_selected_bounds dg m e V F (κ + c) ρ s
    A B 1 w (by dsimp [A]; positivity) (by dsimp [B]; positivity) zero_le_one ?_ _ ?_
  · exact mul_nonneg (add_nonneg
      (mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le)
      (Real.exp_pos _).le) hCost
  · intro b S a
    let dat := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
    let pivot (i : Fin (r + 1)) : Fin (dat.family.words i).length :=
      Fin.cast (dat.length i).symm ⟨0, by omega⟩
    have hsep (i : Fin (r + 1)) (j : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ) (hγ : γ ≠ 0) :
        (T.scale : ℝ) / (8 * H) ≤ ‖rgIntegerDisplacement (e i j + γ.val - e root j₀)‖ :=
      hsites T hN hT _ (he i j) _ (he root j₀) γ hγ
    have hb := hselected D hD T hT k g hstop hg Krate Cp hCp hRate hShell hPoint θ hθ
      dat ρ hρ V hV m e F hF dat.even root hroot pivot eOut hOut ((T.scale : ℝ) / (8 * H)) hsep ζ hζ
    refine hb.trans_eq ?_
    have hfactor := dat.mixedScoreFactor_eq A B 1 (wR * lineCost) (wS * lineCost)
      (fun i => M i (a.val i)) _ (fun i => dat.mixedPlanarColorMass_mul_factorial i (e i) V (F i) (κ + c) ρ s)
    dsimp only at hfactor
    simp only [one_pow, mul_one, ← add_mul] at hfactor
    change _ = ((wR + wS) * lineCost) * ((4 * 1 ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => dat.degree i + 2 - dat.retained i)) : ℝ) *
      (∏ i, A ^ dat.retained i * B ^ (dat.degree i + 2 - dat.retained i)) * ∏ i, M i (a.val i))
    simp only [one_pow, mul_one]
    convert hfactor using 1
    ring

/-- Compare the two actual mixed charts at a fixed vector of incoming degrees. -/
theorem sourceRGShellBounds_physicalMixedColorChart_sub_norm_le_of_pinnedNorm_uniform_of_rateCap
    (H I lo κ c₁ cΓ a cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hcap : 0 < cap) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ c ≤ cap ∧ 0 < factor ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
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
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {r : ℕ} (dg : Fin (r + 1) → ℕ) (V : Fin (r + 1) → JetKernel D.shell.p),
      ∀ (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
        (F : Fin (r + 1) → PlanarSourcedJetRows),
      (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
      (∀ i j, e i j ∈ sites) → ∀ (root : Fin (r + 1)), 0 < m root →
      ∀ {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ), Set.range eOut ⊆ ⋃ i, Set.range (e i) →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let χ (a : JetLeg) := if a.1.val % 2 = 0 then
        (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
      let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (a j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hκIn : 0 ≤ κ + c) (hV : ∀ i, (V i).FiniteAt (κ + c) ρ s)
        (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1),
      ∀ (v : Fin (r + 1) → SourcedJetChart Γ),
      (∀ i, m i ≠ 0 → sourcedJetChartDecode Γ (fun j => (e i j : Q[Γ])) 2 (κ + c) ρ s (v i) =
        fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            (F i) n a x) →
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let U := fun i => (V i).periodizedChart Γ phase hphase (κ + c) ρ s
        hκIn hρ hs (hV i)
      let child i := if m i = 0 then SourcedBBFChild.bulk (U i)
        else SourcedBBFChild.sourced (m i) (fun j => (e i j : Q[Γ])) (v i)
      let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
      let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
      let lineCost := (∏ _ ∈ pins, s ^ 2 * ((Cp / cg) * factor)) *
        ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, c₁ / cg
      let wR := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2))))
      let wS := Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let w := (wR + wS) * lineCost
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let M (i : Fin (r + 1)) := sourcedMixedPlanarColorMass (e i) (V i) (F i) (κ + c) ρ s (dg i)
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
      ‖(∑ b : {b // b ∈ E}, ∑ S, ∑ a,
        let d := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
        sourcedBBFRescaledDatumChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ hs ζ
          d.nonconstant d.family J
          (fun i => (child i).kernel τ (κ + c) s (d.degree i) (d.color i) (d.length i))) -
        (∑ b : {b // b ∈ E}, ∑ S, ∑ a,
        (jetKernelOneStepDatumOfFiber (by omega) dg b.val S a).periodizedMixedChart Γ eOut D k g θ
          κ ρ cg hρ ζ V F m)‖ ≤
        w * (jetKernelOneStepCountedBranching (fun i => dg i + 2) A B 1 *
          ∏ i, ∑ a, M i a) := by
  intro cg
  obtain ⟨L, c, factor, hL, hc, hcCap, hFactor, hcount⟩ :=
    sourceRGShellBounds_physicalMixedSelection_sum_norm_le_of_pinnedNorm_uniform_of_rateCap H I lo κ c₁ cΓ a cap hH hI hlo
      hκ hc₁ hcΓ ha hcap
  refine ⟨L, c, factor, hL, hc, hcCap, hFactor, ?_⟩
  intro sites
  obtain ⟨N₀, hN₀⟩ := hcount sites
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ r dg V m e F hF he root hroot
    m₀ eOut hOut τ χ phase hκIn hV hphase v hv hs U child E pins lineCost wR wS w A B M J
  have hcg : cΓ ≤ cg := le_max_left _ _
  refine (?_ : _ ≤ ∑ b : {b // b ∈ E}, ∑ S, ∑ a,
      ‖(jetKernelOneStepDatumOfFiber (by omega) dg b.val S a).mixedScoreChart Γ eOut D k g θ
          κ ρ cg hρ ζ V F root m‖).trans
    (hN₀ D hD T hT hN k g hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ dg V hV m e F hF he root hroot eOut hOut)
  simp only [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  let d := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
  exact le_of_eq (congrArg norm (d.physicalChart_sub_eq_mixedScore_of_decoded_rows Γ D k g θ hθ
    κ (κ + c) ρ c₁ cΓ cg hκIn hρ ζ hg hcg V m e F root hroot eOut hV hphase hF v hv))

private theorem cappedPinned_prod_partition {ι : Type*} [Fintype ι] [DecidableEq ι] (root : ι)
    (pinned : ι → Prop) [DecidablePred pinned] (M : ι → ℝ) (P Λ : ℝ)
    (pins : Finset {i : ι // i ≠ root}) (hpins : ∀ i, i ∈ pins ↔ pinned i.val) :
    ((∏ _ ∈ pins, P) * ∏ _ : {i : {i : ι // i ≠ root} // i ∉ pins}, Λ) * (∏ i, M i) =
      M root * ∏ j : {i : ι // i ≠ root}, (if pinned j.val then P else Λ) * M j.val := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite]
  have hPins : Finset.univ.filter (fun i : {i : ι // i ≠ root} => pinned i.val) = pins := by
    ext i
    simp [hpins]
  rw [hPins]
  have hRest : (∏ i : {i : ι // i ≠ root}, M i.val) =
      ∏ i ∈ Finset.univ.erase root, M i :=
    (Finset.prod_subtype _ (fun i => by simp) M).symm
  have hComp :
      (∏ _ : {i : {i : ι // i ≠ root} // i ∉ pins}, Λ) =
        ∏ _ ∈ Finset.univ.filter (fun i : {i : ι // i ≠ root} => ¬pinned i.val), Λ :=
    (Finset.prod_subtype (p := fun i : {i : ι // i ≠ root} => i ∉ pins)
      (Finset.univ.filter (fun i : {i : ι // i ≠ root} => ¬pinned i.val))
      (fun i => by simp [hpins]) (fun _ => Λ)).symm
  rw [hComp, ← Finset.prod_erase_mul _ M (Finset.mem_univ root), ← hRest]
  ring

/-- The physical comparison for a fixed degree vector and source allocation. The rooted sourced mass is charged
once. Every other source-bearing child pays its pinned line cost. -/
theorem sourceRGShellBounds_physicalMixedAllocation_sub_norm_le_of_pinnedNorm_uniform_of_rateCap
    (H I lo κ c₁ cΓ a cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hcap : 0 < cap) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ c ≤ cap ∧ 0 < factor ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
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
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {r m cap : ℕ} (e : Fin m → ℤ × ℤ) (hm : 0 < m) (he : ∀ j, e j ∈ sites)
        (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows),
      planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let χ (a : JetLeg) := if a.1.val % 2 = 0 then
        (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
      let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (a j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hκIn : 0 ≤ κ + c) (hV : V.FiniteAt (κ + c) ρ s)
        (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1) (v : SourcedJetChart Γ),
      sourcedJetChartDecode Γ (fun j => (e j : Q[Γ])) 2 (κ + c) ρ s v =
        (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            F n a x) →
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let U := V.periodizedChart Γ phase hphase (κ + c) ρ s hκIn hρ hs hV
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let wR := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2))))
      let wS := Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let P := s ^ 2 * ((Cp / cg) * factor)
      let Λ := c₁ / cg
      let M := fun j => ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s j b
      let M₀ := fun j => ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ)
        V F (κ + c) ρ s j b
      ∀ (d : Fin (r + 1) → Fin cap) (b : Fin (r + 1) → Bool) (root : Fin (r + 1)),
      b root = true →
      ‖sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
            (fun i => (d i).val) (fun i => if b i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) -
          periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) b‖ ≤
        (wR + wS) * (jetKernelOneStepCountedBranching (fun i => (d i).val + 2) A B 1 *
          (M (d root).val * ∏ j : {j : Fin (r + 1) // j ≠ root},
            if b j.val then P * M (d j.val).val else Λ * M₀ (d j.val).val)) := by
  intro cg
  obtain ⟨L, c, factor, hL, hc, hcCap, hFactor, hbound⟩ :=
    sourceRGShellBounds_physicalMixedColorChart_sub_norm_le_of_pinnedNorm_uniform_of_rateCap H I lo κ c₁ cΓ a cap
      hH hI hlo hκ hc₁ hcΓ ha hcap
  refine ⟨L, c, factor, hL, hc, hcCap, hFactor, ?_⟩
  intro sites
  obtain ⟨N₀, hbound⟩ := hbound sites
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ r m cap e hm he V F hF
    τ χ phase hκIn hV hphase v hv hs U J A B wR wS P Λ M M₀ d b root hroot
  let mb (i : Fin (r + 1)) := if b i then m else 0
  let eb (i : Fin (r + 1)) : Fin (mb i) → ℤ × ℤ := sourcedAllocationPositions e (b i)
  have he' (t : Bool) : ∀ j, sourcedAllocationPositions e t j ∈ sites := by
    cases t
    · intro j
      exact Fin.elim0 j
    · exact he
  have hFb' (t : Bool) : (if t then m else 0) ≠ 0 →
      planarSourcedJetRowNorm (sourcedAllocationPositions e t) F 2 (κ + c) ρ s < ⊤ := by
    cases t
    · simp
    · exact fun _ => hF
  have hbroot : 0 < mb root := by simpa [mb, hroot] using hm
  have hRange (t : Bool) (ht : t = true) :
      Set.range e = Set.range (sourcedAllocationPositions e t) := by
    subst t
    rfl
  have hout : Set.range e ⊆ ⋃ i, Set.range (eb i) := by
    rw [hRange (b root) hroot]
    exact Set.subset_iUnion (fun i => Set.range (eb i)) root
  have hvb' (t : Bool) : (if t then m else 0) ≠ 0 →
      sourcedJetChartDecode Γ (fun j => (sourcedAllocationPositions e t j : Q[Γ])) 2 (κ + c) ρ s v =
        (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            F n a x) := by
    cases t
    · exact fun h => (h rfl).elim
    · exact fun _ => hv
  have h := hbound D hD T hT hN k g hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ
    (fun i => (d i).val) (fun _ => V) mb eb (fun _ => F) (fun i => hFb' (b i)) (fun i => he' (b i)) root hbroot e hout hκIn (fun _ => hV)
    hphase (fun _ => v) (fun i => hvb' (b i))
  have hc (t : Bool) :
      (if (if t then m else 0) = 0 then SourcedBBFChild.bulk U
        else .sourced (if t then m else 0) (fun j => (sourcedAllocationPositions e t j : Q[Γ])) v) =
      (if t then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) := by
    cases t <;> simp [hm.ne', sourcedAllocationPositions]
  have hmass (t : Bool) (j : ℕ) :
      (∑ a, sourcedMixedPlanarColorMass (sourcedAllocationPositions e t) V F (κ + c) ρ s j a) =
        if t then M j else M₀ j := by
    cases t <;> rfl
  let pins := (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root}).filter (fun i => mb i.val ≠ 0)
  change ‖(∑ b₀ : {b₀ // b₀ ∈ Fintype.piFinset (fun i => Finset.range ((d i).val + 2 + 1))}, ∑ S, ∑ a,
      let dat := jetKernelOneStepDatumOfFiber (by omega) (fun i => (d i).val) b₀.val S a
      sourcedBBFRescaledDatumChart Γ (fun j => (e j : Q[Γ])) κ ρ s cg hρ hs ζ dat.nonconstant dat.family J
        (fun i => (if mb i = 0 then SourcedBBFChild.bulk U else .sourced (mb i) (fun j => (eb i j : Q[Γ])) v)
          |>.kernel τ (κ + c) s (dat.degree i) (dat.color i) (dat.length i))) -
      periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) b‖ ≤
    ((wR + wS) * ((∏ _ ∈ pins, P) * ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, Λ)) *
      (jetKernelOneStepCountedBranching (fun i => (d i).val + 2) A B 1 *
        ∏ i, ∑ a, sourcedMixedPlanarColorMass (eb i) V F (κ + c) ρ s (d i).val a) at h
  simp only [eb, mb, hc, hmass] at h
  unfold sourcedBBFReservedColorChartSum
  refine h.trans_eq ?_
  change ((wR + wS) * ((∏ _ ∈ pins, P) * ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, Λ)) *
    (jetKernelOneStepCountedBranching (fun i => (d i).val + 2) A B 1 *
      ∏ i, if b i then M (d i).val else M₀ (d i).val) = _
  have hPartition :
      ((∏ _ ∈ pins, P) * ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, Λ) *
          (∏ i, if b i then M (d i).val else M₀ (d i).val) =
        (if b root then M (d root).val else M₀ (d root).val) *
          ∏ j : {i : Fin (r + 1) // i ≠ root},
            (if mb j.val ≠ 0 then P else Λ) * (if b j.val then M (d j.val).val else M₀ (d j.val).val) :=
    cappedPinned_prod_partition root (fun j => mb j ≠ 0)
      (fun i => if b i then M (d i).val else M₀ (d i).val) P Λ pins (fun i => by simp [pins])
  rw [show ∀ l x y z : ℝ, l * x * (y * z) = l * y * (x * z) by intros; ring, hPartition]
  have hline (j : {i : Fin (r + 1) // i ≠ root}) :
      (if mb j.val ≠ 0 then P else Λ) * (if b j.val then M (d j.val).val else M₀ (d j.val).val) =
        if b j.val then P * M (d j.val).val else Λ * M₀ (d j.val).val := by
    cases hi : b j.val <;> simp [mb, hi, hm.ne']
  simp only [hroot, ite_true, hline, mul_assoc]

/-- Compare the entire retained connected series, including the unary
order. The absolute bound uses the planar source norm and one pair of
finite-size weights for every order. -/
theorem sourceRGShellBounds_physicalMixedConnectedSeries_sub_norm_le_of_pinnedNorm_uniform_of_rateCap
    (H I lo κ c₁ cΓ a cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hcap : 0 < cap) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ c ≤ cap ∧ 0 < factor ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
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
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {m cap : ℕ} (e : Fin m → ℤ × ℤ) (hm : 0 < m) (he : ∀ j, e j ∈ sites)
        (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows),
      planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let χ (a : JetLeg) := if a.1.val % 2 = 0 then
        (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
      let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (a j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hκIn : 0 ≤ κ + c) (hV : V.FiniteAt (κ + c) ρ s)
        (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1) (v : SourcedJetChart Γ),
      sourcedJetChartDecode Γ (fun j => (e j : Q[Γ])) 2 (κ + c) ρ s v =
        (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            F n a x) →
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let U := V.periodizedChart Γ phase hphase (κ + c) ρ s hκIn hρ hs hV
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let wR := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2))))
      let wS := Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let P := s ^ 2 * ((Cp / cg) * factor)
      let Λ := c₁ / cg
      let M := fun j => ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s j b
      let M₀ := fun j => ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ)
        V F (κ + c) ρ s j b
      A + 4 * B ≤ 1 →
      let bulkMass := (V.normAt (κ + c) ρ s).toReal
      let sourceMass := (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal
      Λ * bulkMass + P * sourceMass ≤ 1 →
      let difference (r : ℕ) := (∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
          ∑ d : Fin (r + 1) → Fin cap,
            (sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
              (fun i => (d i).val) (fun i => if a i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) -
            periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) a))
      Summable (fun r => ‖difference r‖) ∧
        ‖∑' r, difference r‖ ≤ 6 * (wR + wS) * sourceMass := by
  intro cg
  obtain ⟨L, c, factor, hL, hc, hcCap, hFactor, hbound⟩ :=
    sourceRGShellBounds_physicalMixedAllocation_sub_norm_le_of_pinnedNorm_uniform_of_rateCap H I lo κ c₁ cΓ a cap
      hH hI hlo hκ hc₁ hcΓ ha hcap
  refine ⟨L, c, factor, hL, hc, hcCap, hFactor, ?_⟩
  intro sites
  obtain ⟨N₀, hbound⟩ := hbound sites
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ m cap e hm he V F hF
    τ χ phase hκIn hV hphase v hv hs U J A B wR wS P Λ M M₀ hAB bulkMass sourceMass hsmall difference
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left _ _)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hw : 0 < wR + wS :=
    add_pos (mul_pos (zero_lt_two.trans_le (le_max_right _ _)) (Real.exp_pos _)) (Real.exp_pos _)
  have hBulk : (∑ j : Fin cap, M₀ j.val) ≤ bulkMass :=
    sourcedMixedPlanarColorMass_bulk_cap_le V F (κ + c) ρ s hρ hs hV cap
  have hSource : (∑ j : Fin cap, M j.val) ≤ sourceMass :=
    sourcedMixedPlanarColorMass_sourced_cap_le e hm.ne' V F (κ + c) ρ s hρ hs hV hF cap
  have hCapped : Λ * (∑ j : Fin cap, M₀ j.val) + P * (∑ j : Fin cap, M j.val) ≤ 1 :=
    (add_le_add (mul_le_mul_of_nonneg_left hBulk hΛ) (mul_le_mul_of_nonneg_left hSource hP)).trans hsmall
  let f (r : ℕ) (d : Fin (r + 1) → Fin cap) (a : Fin (r + 1) → Bool) :=
    sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
      (fun i => (d i).val) (fun i => if a i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) -
    periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) a
  obtain ⟨hSum, hLe⟩ := sourcedMixedPinned_connected_series_le_of_selected A B Λ P (wR + wS)
    (by dsimp only [A]; positivity) (by dsimp only [B]; positivity) hΛ hP hw hAB
    (fun j => M₀ j.val) (fun j => M j.val)
    (fun _ => Finset.sum_nonneg fun _ _ => sourcedMixedPlanarColorMass_nonneg ..)
    (fun _ => Finset.sum_nonneg fun _ _ => sourcedMixedPlanarColorMass_nonneg ..) hCapped f (by
      intro r d b root hroot
      exact hbound D hD T hT hN k g hstop hg Krate Cp hCp hRate hShell hPoint θ hθ
        ρ hρ ζ hζ e hm he V F hF hκIn hV hphase v hv d b root hroot)
  exact ⟨hSum, (norm_tsum_le_tsum_norm hSum).trans
    (hLe.trans (mul_le_mul_of_nonneg_left hSource (by positivity)))⟩

/-- The physical one-shell difference with the omitted planar degrees included.
A common parent-line budget serves both series and the omitted degrees. -/
theorem sourceRGShellBounds_physicalMixedConnectedSeries_sub_fullPlanar_norm_le_of_pinnedNorm_uniform_of_rateCap
    (H I lo κ c₁ cΓ a s₀ cap : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hs₀ : 0 < s₀) (hcap : 0 < cap) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor rate : ℝ, 0 < L ∧ 0 < c ∧ c ≤ cap ∧ 0 < factor ∧ 0 < rate ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
      ∀ {nd : ℕ}, (Fin nd ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      s ≤ s₀ → lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (Krate Cp : ℝ), 0 ≤ Cp → κ + c + a * Real.sqrt (Real.sqrt 2) ≤ Krate →
      SourceRGShellBounds D k Krate c₁ cΓ g →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight Krate s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {m : ℕ} (e : Fin m → ℤ × ℤ) (hm : 0 < m) (he : ∀ j, e j ∈ sites)
        (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows),
      planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let χ (a : JetLeg) := if a.1.val % 2 = 0 then
        (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
      let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (a j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hκIn : 0 ≤ κ + c) (hV : V.FiniteAt (κ + c) ρ s)
        (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1) (v : SourcedJetChart Γ),
      sourcedJetChartDecode Γ (fun j => (e j : Q[Γ])) 2 (κ + c) ρ s v =
        (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            F n a x) →
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let U := V.periodizedChart Γ phase hphase (κ + c) ρ s hκIn hρ hs hV
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let wR := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2))))
      let wS := Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let P := s ^ 2 * ((Cp / cg) * factor)
      let Λ := c₁ / cg
      A + 4 * B ≤ 1 →
      let bulkMass := (V.normAt (κ + c) ρ s).toReal
      let sourceMass := (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal
      Λ * bulkMass + P * sourceMass ≤ 1 →
      let torus (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        ∑ d : Fin (r + 1) → Fin (2 * nd),
          sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
            (fun i => (d i).val) (fun i => if a i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U)
      let plane (r : ℕ) := ∑' d : Fin (r + 1) → ℕ,
        ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
          periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m d a
      let error := 6 * ((wR + wS) + Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s))) * sourceMass
      let carry := sourcedJetHalfCarry Γ (fun j => (e j : Q[Γ])) 2 κ ρ s hκ.le hρ hs
      Summable (fun r => ‖torus r‖) ∧ Summable (fun r => ‖plane r‖) ∧
        ‖(∑' r, torus r) - ∑' r, plane r‖ ≤ error ∧
        ∀ C D : SourcedJetChart Γ,
          ‖((∑' r, torus r) - carry C) - ((∑' r, plane r) - carry D)‖ ≤ error + 2 * ‖C - D‖ := by
  intro cg
  obtain ⟨L, c, fR, hL, hc, hcCap, hfR, hRetained⟩ :=
    sourceRGShellBounds_physicalMixedConnectedSeries_sub_norm_le_of_pinnedNorm_uniform_of_rateCap H I lo κ c₁ cΓ a cap
      hH hI hlo hκ hc₁ hcΓ ha hcap
  obtain ⟨fP, hfP, hPointBudget⟩ := windingImagePoint_uniform hH hlo ha
  obtain ⟨rate, hRate, hTail⟩ := periodizedSourcedBBFConnected_tail_le_of_point H s₀
    (zero_lt_one.trans_le hH) hs₀
  refine ⟨L, c, max fR fP, rate, hL, hc, hcCap, hfR.trans_le (le_max_left _ _), hRate, ?_⟩
  intro sites
  obtain ⟨N₀, hRetained⟩ := hRetained sites
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN nd grid k g s Γ hs₀' hstop hg Krate Cp hCp hK hShell hPoint θ hθ ρ hρ ζ hζ
    m e hm he V F hF τ χ phase hκIn hV hphase v hv hs U J A B wR wS P Λ hAB bulkMass sourceMass hsmall torus plane error carry
  have hcost : cΓ ≤ cg := le_max_left _ _
  have hcg := hcΓ.trans_le hcost
  have hsource : 0 ≤ sourceMass := ENNReal.toReal_nonneg
  have hBudget {f : ℝ} (hf : f ≤ max fR fP) :
      Λ * bulkMass + s ^ 2 * ((Cp / cg) * f) * sourceMass ≤ 1 := by
    apply le_trans _ hsmall
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf (div_nonneg hCp hcg.le)) (sq_nonneg s)) hsource)
  have hRet := @hRetained D hD T hT hN k g hstop hg Krate Cp hCp hK hShell hPoint
    θ hθ ρ hρ ζ hζ m (2 * nd) e hm he V F hF hκIn hV hphase v hv hAB (hBudget (le_max_left _ _))
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  obtain ⟨_, _, _, hPlanarPoint, _⟩ := hPointBudget T hT D k hCp g hShell hPoint hstop
    τ hτ cg hcg κ c hκ.le hc.le hK
  let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
  have hG (l b : JetLeg × (ℤ × ℤ)) : G l b = G (l.1, l.2 - b.2) (b.1, 0) := by
    simp only [G, finiteVolumeBBFLiftedUnitPairing, sub_zero]
  have hPoint' (l b : JetLeg × (ℤ × ℤ)) :
      ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ (Cp / cg) * fP := by
    rw [hG]
    exact hPlanarPoint l.1 b.1 (l.2 - b.2)
  obtain ⟨_, hFull, hTailSum, hTailNorm⟩ := hTail T hT grid D k g hs₀' θ hθ
    κ c ρ cg c₁ cΓ ((Cp / cg) * fP) hκ.le hc.le hρ hcg hc₁.le hcost
    (mul_nonneg (div_nonneg hCp hcg.le) hfP.le) hg ζ hζ e hm V F hV hF hPoint' hAB (hBudget (le_max_right _ _))
  let p (r : ℕ) := ∑ d : Fin (r + 1) → Fin (2 * nd),
    ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) a
  have heq (r : ℕ) : torus r - p r =
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false), ∑ d : Fin (r + 1) → Fin (2 * nd),
        (sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
          (fun i => (d i).val) (fun i => if a i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) -
          periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) a) := by
    dsimp only [torus, p]
    simp only [Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  have hTP : Summable (fun r => ‖torus r - p r‖) := by simpa only [heq] using hRet.1
  have hP : Summable (fun r => ‖p r‖) := (hTailSum.add hFull).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun r => by simpa only [sub_add_cancel] using
      (norm_add_le (p r - plane r) (plane r))
  have hTorus : Summable (fun r => ‖torus r‖) := (hTP.add hP).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun r => by simpa only [sub_add_cancel] using
      (norm_add_le (torus r - p r) (p r))
  have hb : ‖(∑' r, torus r) - ∑' r, p r‖ ≤ 6 * (wR + wS) * sourceMass := by
    rw [← hTorus.of_norm.tsum_sub hP.of_norm]
    simpa only [heq] using hRet.2
  have hConnected : ‖(∑' r, torus r) - ∑' r, plane r‖ ≤ error := by
    calc
      _ = ‖((∑' r, torus r) - ∑' r, p r) + ((∑' r, p r) - ∑' r, plane r)‖ := by
        congr 1
        abel
      _ ≤ ‖(∑' r, torus r) - ∑' r, p r‖ + ‖(∑' r, p r) - ∑' r, plane r‖ := norm_add_le _ _
      _ ≤ _ := (add_le_add hb hTailNorm).trans_eq (by dsimp only [error]; ring)
  refine ⟨hTorus, hFull, hConnected, fun C D => ?_⟩
  rw [show ((∑' r, torus r) - carry C) - ((∑' r, plane r) - carry D) =
    ((∑' r, torus r) - ∑' r, plane r) - (carry C - carry D) by abel]
  exact (norm_sub_le _ _).trans (add_le_add hConnected
    (sourcedJetHalfCarry_sub_norm_le Γ (fun j => (e j : Q[Γ])) κ ρ s hκ.le hρ hs C D))

end TiltedIsing.Impl.RG
