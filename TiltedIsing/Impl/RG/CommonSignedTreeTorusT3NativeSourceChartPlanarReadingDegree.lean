-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarMixedReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellScoreChart
import Mathlib.Tactic

/-! # Receiving degree of a signed lifted planar datum -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- Exterior averaging does not change the receiving degree of a
homogeneous contraction. -/
theorem sourcedBBFRescaledRowChart_alternating_decode_eq_zero_of_degree_ne
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m r q k n : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (hk : 2 ≤ k) (hn : k ≠ n + 2)
    (R : (Fin k → JetLeg) → (Fin k → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) :
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ (half_pos hs)
        (sourcedBBFRescaledRowChart Γ e κ ρ s cg hρ hs ζ (r := r) (q := q) hk R))
      n α x = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      have hk' : k ≠ n := by omega
      rw [sourcedJetChartAlternating_decode]
      simp only [sourcedBBFRescaledRowChart, sourcedJetChartOfDegree_decode,
        sourcedJetRowsOfDegree, dite_eq_right hk', jetKernelOneStepAlternating, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private theorem planarReceivingLift_cast_tsum
    (Γ : AddSubgroup (ℤ × ℤ)) {k n : ℕ} (h : k = n)
    (α : Fin n → JetLeg) (x : Fin n → (ℤ × ℤ) ⧸ Γ)
    (χ : JetLeg → AddChar (ℤ × ℤ) ℂ)
    (K : (Fin k → JetLeg) → (Fin k → ℤ × ℤ) → ℂ) :
    (∑' v : HmsosSampledShellPositionLifts Γ (x ∘ Fin.cast h),
      (∏ j, χ ((α ∘ Fin.cast h) j) (v.val j)) * K (α ∘ Fin.cast h) v.val) =
    ∑' v : HmsosSampledShellPositionLifts Γ x,
      (∏ j, χ (α j) (v.val j)) * sourceRGRawSector K n α v.val := by
  subst n
  change (∑' v : HmsosSampledShellPositionLifts Γ x,
    (∏ j, χ (α j) (v.val j)) * K α v.val) = _
  simp only [sourceRGRawSector, dite_true]

/-- A selected planar datum reads on the same fixed quotient word at every
receiving degree. Outside its own degree both reads vanish. -/
theorem JetKernelOneStepColorDatum.periodizedMixedChart_alternating_read_of_pinned_norm
    {r n m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (a : Fin (r + 1) → Bool) (root : Fin (r + 1)) (hroot : a root = true)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) :
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let U := d.periodizedMixedChart Γ e D k g θ κ ρ cg hρ ζ (fun _ => V) (fun _ f => S (f + 2))
      (fun i => if a i then m else 0)
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    sourcedJetChartDecode Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s / 2)
      (sourcedJetChartAlternating Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s / 2) hρ
        (half_pos hs) U) n α x =
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        ∑' v : HmsosSampledShellPositionLifts Γ x, (∏ j, χ (α j) (v.val j)) *
          sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
            (fun i => if a i then S else V.value) (n + 2) α v.val := by
  classical
  intro s hs τ χ G U hV hS hPoint
  by_cases hn : d.external = n + 2
  · let m' (i : Fin (r + 1)) := if a i then m else 0
    let e' (i : Fin (r + 1)) : Fin (m' i) → ℤ × ℤ := fun j =>
      e ⟨j.val, j.isLt.trans_le (by dsimp only [m']; split_ifs <;> omega)⟩
    have he' : Set.range e ⊆ ⋃ i, Set.range (e' i) := by
      rintro y ⟨i, rfl⟩
      have hi : i.val < m' root := by simpa only [m', hroot, ite_true] using i.isLt
      exact Set.mem_iUnion.mpr ⟨root, ⟨⟨i.val, hi⟩, rfl⟩⟩
    have hm' : 0 < m' root := by simpa only [m', hroot, ite_true] using hm
    have hp (i : Fin (r + 1)) : 0 < (d.family.words i).length := by
      rw [d.length]
      omega
    have hnorm (i : Fin (r + 1)) (hi : m' i ≠ 0) :
        planarSourcedJetRowNorm (e' i) (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ := by
      have hai : a i = true := by
        cases h : a i
        · exact (hi (by simp [m', h])).elim
        · rfl
      have hMi : m' i = m := by simp [m', hai]
      have heq : e' i = e ∘ Fin.cast hMi := rfl
      rw [heq]
      have hCast (l : ℕ) (hl : l = m) :
          planarSourcedJetRowNorm (e ∘ Fin.cast hl) (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ := by
        subst l
        simpa using hS
      exact hCast (m' i) hMi
    have hRead := d.periodizedMixedChart_alternating_decode_of_pinned_norm hn Γ e D k g θ hθ
      κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ (fun _ => V) (fun _ => S)
      m' e' root hm' (fun i => ⟨0, hp i⟩) he' α x (fun _ => hV) hnorm hPoint
    dsimp only [U]
    rw [hRead]
    apply congrArg ((((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) * ·)
    have hInput : (fun i => if m' i = 0 then V.value else S) =
        fun i => if a i then S else V.value := by
      funext i
      cases h : a i <;> simp [m', h, hm.ne']
    simp only [hInput]
    let K : (Fin d.external → JetLeg) → (Fin d.external → ℤ × ℤ) → ℂ :=
      jetKernelOneStepAlternatingContraction d.family (sourceRGShellPairing D g).value
        (sourceRGRawMaskedInput d.family d.mask (fun i => if a i then S else V.value))
    change (∑' v : HmsosSampledShellPositionLifts Γ (x ∘ Fin.cast hn),
      (∏ j, χ ((α ∘ Fin.cast hn) j) (v.val j)) *
        sourceRGRawSector K d.external (α ∘ Fin.cast hn) v.val) =
      ∑' v : HmsosSampledShellPositionLifts Γ x,
        (∏ j, χ (α j) (v.val j)) * sourceRGRawSector K (n + 2) α v.val
    refine Eq.trans ?_ (planarReceivingLift_cast_tsum Γ hn α x χ K)
    apply tsum_congr
    intro v
    congr 1
    change (if h : d.external = d.external then _ else 0) = _
    rw [dite_eq_left rfl]
  · dsimp only [U]
    unfold JetKernelOneStepColorDatum.periodizedMixedChart
    dsimp only
    rw [sourcedBBFRescaledRowChart_alternating_decode_eq_zero_of_degree_ne
      Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) κ ρ (infraredScale D.shell k) cg hρ hs ζ
      (r := r) (q := d.pairs) d.nonconstant hn]
    have hraw (v : Fin (n + 2) → ℤ × ℤ) :
        sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
          (fun i => if a i then S else V.value) (n + 2) α v = 0 := by
      change (if h : n + 2 = d.external then _ else 0) = 0
      exact dite_eq_right (Ne.symm hn)
    simp only [hraw, mul_zero, tsum_zero]

end TiltedIsing.Impl.RG

end
