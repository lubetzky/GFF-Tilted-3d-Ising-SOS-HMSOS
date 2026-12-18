-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalColorChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteReceiving
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedLiftedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedProfileSum
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic

/-! # Absolute lift mass for a selected colour datum -/

public section

namespace TiltedIsing.Impl.RG

open Classical Transfer

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The absolute lift mass of each selected planar row in the units of the
half-scale chart. Absolute values are taken after the complete signed
contraction at each lift and before summing lifts. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.absoluteLiftMixedChart
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (κ ρ cg : ℝ) (hρ : 0 < ρ) (ζ : ℂ)
    (V : Fin (r + 1) → JetKernel D.shell.p) (F : Fin (r + 1) → PlanarSourcedJetRows)
    (m : Fin (r + 1) → ℕ) : SourcedJetChart Γ :=
  let s := infraredScale D.shell k
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let χ (a : JetLeg) := if a.1.val % 2 = 0 then
    (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
  let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
  let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
  sourcedBBFRescaledRowChart Γ (fun i => (eOut i : Q[Γ])) κ ρ s cg hρ
    (div_pos D.shell.dStar.property (by positivity)) ζ (r := r) (q := d.pairs) d.nonconstant
    (fun α x => jetKernelOneStepDatumNormalization d.family *
      (((∑ z : Fin (d.pairs + d.pairs) → JetLeg × Q[Γ],
        ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
          ‖finiteVolumeBBFLiftedWordBulk d.family K G v.val‖) : ℝ) : ℂ))

/-- The absolute lift mass uses the point line cost for each extra sourced
child and the integrated line cost for each bulk child. -/
theorem JetKernelOneStepColorDatum.absoluteLiftMixedChart_norm_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1))
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : Fin (r + 1) → JetKernel D.shell.p) (m : Fin (r + 1) → ℕ)
    (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ) (F : Fin (r + 1) → PlanarSourcedJetRows)
    (heven : ∀ i, Even (d.degree i + 2)) (root : Fin (r + 1)) (hroot : 0 < m root)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i)) :
    let s := infraredScale D.shell k
    (∀ i, (V i).FiniteAt (κ + c) ρ s) →
    (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (F i) 2 (κ + c) ρ s < ⊤) →
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let u (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
    let Nm i := if m i = 0 then (d.family.words i).length.factorial * d.inputMass V (κ + c) s u i
      else (d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm (e i) (F i) (κ + c) ρ s
          (d.color i) a x)).toReal
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    ‖d.absoluteLiftMixedChart Γ eOut D k g θ κ ρ cg hρ ζ V F m‖ ≤
      ((4 / ((r + 1).factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ d.external *
        (Real.sqrt cg / ρ) ^ (2 * d.pairs)) / ∏ i, ((d.family.words i).length.factorial : ℝ)) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin d.pairs ⊕ Fin d.pairs // Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * ((∏ _ ∈ pins, s ^ 2 * P) *
          ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, c₁ / cg))) := by
  intro s hV hF τ χ u Nm G pins hPoint
  let K i := if m i = 0 then d.liftedInput V τ ρ s i else d.liftedSourcedInput (F i) χ ρ s i
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hline := lastMode_liftedShellLine_of_sourceBounds hg hcg τ hτ
  have hG (t : ℤ × ℤ) (l b : JetLeg × (ℤ × ℤ)) : G (l.1, l.2 + t) (b.1, b.2 + t) = G l b := by
    simp only [G, finiteVolumeBBFLiftedUnitPairing, add_sub_add_right_eq_sub]
  have hGram (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) h : ‖sourcedResidualIntegral d.family h
      (jetKernelOneStepCovariance G (fun i => v (Fin.castAdd d.external i)))‖ ≤ 1 := by
    exact sourceRGShellBounds_sourcedResidualIntegral_le_one τ hτ D k (κ + c) c₁ cΓ cg
      g hg hcost d.family h v
  obtain ⟨hMass, _, hdom, _, _⟩ := d.mixedAnchor_profiles_of_norm Γ θ hθ
    (κ + c) ρ s hρ hs V hV m e F hF heven root hroot pivot
  have hAbs (i : Fin (r + 1)) (hi : i = root ∨ ∃ j : pins, j.val.val = i) :
      HasSum (fun p : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} × (ℤ × ℤ) =>
        (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (e i) (fun j => (p.1.val j).2 + p.2)))) *
        ‖K i (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖) (Nm i) := by
    have hi' : m i ≠ 0 := by
      rcases hi with hi | ⟨j, hj⟩
      · rw [hi]
        exact hroot.ne'
      · rw [← hj]
        exact (Finset.mem_filter.mp j.property).2
    exact d.mixedAnchor_absolute_hasSum_of_norm θ hθ (κ + c) ρ s hρ hs V m e F i
      hi' (hF i hi') (heven i) (pivot i)
  let Ahat (i : Fin (r + 1)) (y : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}) : ℝ :=
    let profile (t : ℤ × ℤ) :=
      (s ^ 2)⁻¹ * Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
    if m i = 0 then profile 0 else ∑' t, profile t
  obtain ⟨hSummable, hBound⟩ := sourcedLiftedHistoryMass_sum_le_of_pinnedProfiles
    d.family root pivot G hG K e (κ + c) s P (c₁ / cg) hs hP (div_nonneg hc₁ hcg.le)
    hPoint pins (fun l b => (hline l b).1) (fun l b => (hline l b).2) Ahat Nm
    (fun i _ => hdom i.val) (fun i _ => (hMass i.val).summable)
    (fun i _ => (hMass i.val).tsum_eq.le) (fun i hi => (hAbs i hi).summable)
    (fun i hi => (hAbs i hi).tsum_eq.le)
  have hEvenWords (i) : Even (d.family.words i).length := by
    simpa only [d.length] using heven i
  unfold JetKernelOneStepColorDatum.absoluteLiftMixedChart
  refine (sourcedBBFRescaledRowChart_absoluteLift_norm_le_of_historyMass Γ d.family hEvenWords
    d.nonconstant d.external_even G K e eOut hOut κ c ρ s cg hκ hc hρ hs hcg
    ζ hζ hGram hSummable).trans ?_
  exact mul_le_mul_of_nonneg_left hBound (by positivity)

end TiltedIsing.Impl.RG
