-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteSelection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarDegreeTail
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedPlanarMass
import Mathlib.Tactic

/-! # Connected series of absolute planar lift masses -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem planarPinned_prod_partition {ι : Type*} [Fintype ι] [DecidableEq ι] (root : ι)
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

/-- Count the colour masses for one nonempty source allocation. -/
theorem periodizedSourcedBBFColorChartSum_absoluteLift_le_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m : ℕ} (e : Fin m → ℤ × ℤ)
    (hm : 0 < m) (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows)
    (dg : Fin (r + 1) → ℕ) (a : Fin (r + 1) → Bool)
    (root : Fin (r + 1)) (hroot : a root = true) :
    let s := infraredScale D.shell k
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
    let G := finiteVolumeBBFLiftedUnitPairing D (finiteVolumeBBFFlavorTwist D.shell.p θ) g s cg
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    let u (j : ℕ) := ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ)
      V F (κ + c) ρ s j b
    let v (j : ℕ) := ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s j b
    (∑ b : {b // b ∈ Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))}, ∑ S, ∑ col,
      ‖(jetKernelOneStepDatumOfFiber (by omega) dg b.val S col).absoluteLiftMixedChart
        Γ e D k g θ κ ρ cg hρ ζ (fun _ => V) (fun _ => F) (fun i => if a i then m else 0)‖) ≤
      jetKernelOneStepCountedBranching (fun i => dg i + 2)
        (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) 1 *
      (v (dg root) * ∏ j : {i : Fin (r + 1) // i ≠ root},
        if a j.val then (s ^ 2 * P) * v (dg j.val) else (c₁ / cg) * u (dg j.val)) := by
  intro s hV hF G hPoint u v
  let m' (i : Fin (r + 1)) := if a i then m else 0
  let e' (i : Fin (r + 1)) : Fin (m' i) → ℤ × ℤ := sourcedAllocationPositions e (a i)
  have hRoot : 0 < m' root := by simpa only [m', hroot, ite_true] using hm
  have hRange (t : Bool) (ht : t = true) : Set.range (sourcedAllocationPositions e t) =
      Set.range e := by
    subst t
    rfl
  have hOut : Set.range e ⊆ ⋃ i, Set.range (e' i) := by
    rw [← hRange (a root) hroot]
    exact Set.subset_iUnion (fun i => Set.range (e' i)) root
  have hF' (b : Bool) : (if b then m else 0) ≠ 0 →
      planarSourcedJetRowNorm (sourcedAllocationPositions e b) F 2 (κ + c) ρ s < ⊤ := by
    cases b
    · simp
    · exact fun _ => hF
  have hMass (b : Bool) (j : ℕ) :
      (∑ col, sourcedMixedPlanarColorMass (sourcedAllocationPositions e b) V F
        (κ + c) ρ s j col) = if b then v j else u j := by
    cases b <;> rfl
  let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m' i.val ≠ 0)
  have h := sourcedPlanarSelection_sum_absoluteLift_norm_le_of_point Γ dg D k g θ hθ κ c ρ cg c₁ cΓ P
    hκ hc hρ hcg hc₁ hcost hP hg ζ hζ (fun _ => V) m' e' (fun _ => F) root hRoot e hOut
    (fun _ => hV) (fun i => hF' (a i)) hPoint
  dsimp only at h
  simp only [e'] at h
  refine h.trans_eq ?_
  change ((∏ _ ∈ pins, s ^ 2 * P) * ∏ _ :
      {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, c₁ / cg) * (_ *
      ∏ i, ∑ col, sourcedMixedPlanarColorMass (sourcedAllocationPositions e (a i)) V F
        (κ + c) ρ s (dg i) col) = _
  simp_rw [hMass]
  have hprod := planarPinned_prod_partition root (fun i => m' i ≠ 0)
    (fun i => if a i then v (dg i) else u (dg i)) (s ^ 2 * P) (c₁ / cg) pins
    (fun i => by simp [pins])
  rw [mul_left_comm, hprod]
  have hf (j : {i : Fin (r + 1) // i ≠ root}) :
      (if m' j.val ≠ 0 then s ^ 2 * P else c₁ / cg) *
        (if a j.val then v (dg j.val) else u (dg j.val)) =
      if a j.val then (s ^ 2 * P) * v (dg j.val) else (c₁ / cg) * u (dg j.val) := by
    cases hj : a j.val <;> simp [m', hj, hm.ne']
  simp only [hroot, ite_true, hf]

/-- The planar reserved bound sums the individual selected chart norms
jointly over arity and complete degrees, taking absolute values before
the retained lift sum. -/
theorem periodizedSourcedBBF_absoluteLiftColourSeries_summable_of_point
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → ℤ × ℤ)
    (hm : 0 < m) (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows) :
    let s := infraredScale D.shell k
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
    let G := finiteVolumeBBFLiftedUnitPairing D (finiteVolumeBBFFlavorTwist D.shell.p θ) g s cg
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal ≤ 1 →
    Summable (fun z : Σ r : ℕ, (Fin (r + 1) → ℕ) =>
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (z.1 + 1) => false),
        ∑ b : {b // b ∈ Fintype.piFinset (fun i => Finset.range (z.2 i + 2 + 1))}, ∑ S, ∑ col,
          ‖(jetKernelOneStepDatumOfFiber (by omega) z.2 b.val S col).absoluteLiftMixedChart
            Γ e D k g θ κ ρ cg hρ ζ (fun _ => V) (fun _ => F) (fun i => if a i then m else 0)‖) := by
  intro s hV hF G hPoint hReserve hSmall
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let u (n : ℕ) := ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ) V F (κ + c) ρ s n b
  let v (n : ℕ) := ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s n b
  let M (r : ℕ) (d : Fin (r + 1) → ℕ) (a : Fin (r + 1) → Bool) : ℝ :=
    ∑ b : {b // b ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))}, ∑ S, ∑ col,
      ‖(jetKernelOneStepDatumOfFiber (by omega) d b.val S col).absoluteLiftMixedChart
        Γ e D k g θ κ ρ cg hρ ζ (fun _ => V) (fun _ => F) (fun i => if a i then m else 0)‖
  have hM (r d a) : 0 ≤ M r d a := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨hDegree, hArity, _⟩ := sourcedPlanarConnected_tail_le_of_allocations
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cg / ρ) (c₁ / cg) (s ^ 2 * P)
    (V.normAt (κ + c) ρ s).toReal (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal
    (by positivity) (by positivity) (div_nonneg hc₁ hcg.le) (by positivity)
    ENNReal.toReal_nonneg hReserve u v
    (fun _ => Finset.sum_nonneg (fun _ _ => sourcedMixedPlanarColorMass_nonneg ..))
    (fun _ => Finset.sum_nonneg (fun _ _ => sourcedMixedPlanarColorMass_nonneg ..))
    (sourcedMixedPlanarColorMass_bulk_cap_le V F (κ + c) ρ s hρ hs hV)
    (sourcedMixedPlanarColorMass_sourced_cap_le e hm.ne' V F (κ + c) ρ s hρ hs hV hF) hSmall
    M (fun r d a root hr => by
      rw [Real.norm_of_nonneg (hM r d a)]
      exact periodizedSourcedBBFColorChartSum_absoluteLift_le_of_point Γ e hm D k g θ hθ
        κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V F d a root hr hV hF hPoint)
  let mass (r : ℕ) (d : Fin (r + 1) → ℕ) :=
    ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false), M r d a
  have hMass (r d) : 0 ≤ mass r d := Finset.sum_nonneg fun _ _ => hM ..
  apply (summable_sigma_of_nonneg (fun z : Σ r : ℕ, (Fin (r + 1) → ℕ) => hMass z.1 z.2)).mpr
  change (∀ r, Summable (fun d => ‖mass r d‖)) at hDegree
  change Summable (fun r => ‖∑' d, mass r d‖) at hArity
  have hDeg (r : ℕ) : Summable (mass r) := by
    simpa only [Real.norm_of_nonneg (hMass r _)] using hDegree r
  have hOrd : Summable (fun r => ∑' d, mass r d) := by
    have hn (r : ℕ) : 0 ≤ ∑' d, mass r d := tsum_nonneg (hMass r)
    simpa only [Real.norm_of_nonneg (hn _)] using hArity
  exact ⟨hDeg, hOrd⟩

end TiltedIsing.Impl.RG
