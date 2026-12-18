-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly

import Mathlib.Tactic

/-! # Re-expanding the prepared second shell on a Taylor chart

The first output is trimmed term by term. At the next shell the prescribed
local kernel, kinetic subtraction and normalized quartic each have their
own address. The carried coefficients retain every first-shell root choice.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

variable (D : KernelChart)

private theorem map_insert {p} (r : KernelRoots p) (K : JetKernel p)
    (f : JetKernel p → JetKernel p) :
    (r.insert K).map f = (r.map f).insert (f K) := by
  have ht : (f ∘ Sum.elim (fun _ : Unit => K) r.term) =
      Sum.elim (fun _ => f K) (f ∘ r.term) := by
    funext i
    cases i <;> rfl
  let tags := Sum.elim (fun _ : Unit => false) r.initialR
  change KernelRoots.mk (Unit ⊕ r.Ix) (f ∘ Sum.elim (fun _ => K) r.term) tags =
    KernelRoots.mk (Unit ⊕ r.Ix) (Sum.elim (fun _ => f K) (f ∘ r.term)) tags
  rw [ht]

private theorem rootInput_insert_eq {j : ℕ} (h : Hist (j + 1)) (r : KernelRoots D.p) :
    let ζ := 1 + KernelChart.z h
    D.rootInput h (r.insert (D.oldLocal h)) =
      (((r.map (JetKernel.normalize ζ)).insert ((D.oldLocal h).normalize ζ)).insert
        (((D.kin (j + 1) (KernelChart.z h)).smul (-1)).normalize ζ)).insert
          (jetLocalQuartic D.p (h (Fin.last (j + 1))).1.2.2) := by
  simp only [KernelChart.rootInput, Nat.succ_ne_zero, ite_false, map_insert]

/-- Every incoming root retains its address in the no-contraction branch of
the next step. The only coefficient operations along this edge are the fixed
trim and the incoming field normalization. -/
theorem KernelChart.successorCarry_address {j : ℕ} (h : Hist (j + 1)) (r : KernelRoots D.p) :
    let t := r.map (D.rem (j + 1))
    let pre := D.rootInput h (t.insert (D.oldLocal h))
    let out := pre.contract (D.pair h)
    ∃ e : r.Ix ↪ out.Ix, ∀ i,
      out.term (e i) = (D.rem (j + 1) (r.term i)).normalize (1 + KernelChart.z h) ∧
      out.initialR (e i) = r.initialR i := by
  dsimp only
  rw [rootInput_insert_eq]
  refine ⟨⟨fun i => .inl (.inr (.inr (.inr i))), ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  intro i k hik
  exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hik)))

/-- The three local contributions to the prepared successor's absolute mass
are in the units used by its multiplier. -/
@[expose] noncomputable def KernelChart.preparedLocalMass {j : ℕ}
    (h : Hist j) (κ b s : ℝ) : ENNReal :=
  let ζ := 1 + KernelChart.z h
  (jetLocalQuartic D.p (h (Fin.last j)).1.2.2).normAt κ b s +
    (((D.kin j (KernelChart.z h)).smul (-1)).normalize ζ).normAt κ b s +
    ((D.oldLocal h).normalize ζ).normAt κ b s

/-- An exact norm sum over the next prepared family splits off the local
leaves. This accounts for the kinetic leaf even when it cancels in the
signed sum. -/
theorem KernelChart.rootInput_insert_mass {j : ℕ} (h : Hist (j + 1))
    (r : KernelRoots D.p) (κ b s : ℝ) :
    (∑' i, ((D.rootInput h (r.insert (D.oldLocal h))).term i).normAt κ b s) =
      D.preparedLocalMass h κ b s +
        ∑' i, ((r.term i).normalize (1 + KernelChart.z h)).normAt κ b s := by
  let ζ := 1 + KernelChart.z h
  let rm := r.map (JetKernel.normalize ζ)
  let L := (D.oldLocal h).normalize ζ
  let A := ((D.kin (j + 1) (KernelChart.z h)).smul (-1)).normalize ζ
  let Q := jetLocalQuartic D.p (h (Fin.last (j + 1))).1.2.2
  have he : D.rootInput h (r.insert (D.oldLocal h)) = (((rm.insert L).insert A).insert Q) :=
    rootInput_insert_eq D h r
  rw [he, KernelRoots.insert_mass, KernelRoots.insert_mass, KernelRoots.insert_mass]
  let M := ∑' i, ((r.term i).normalize ζ).normAt κ b s
  change Q.normAt κ b s + (A.normAt κ b s + (L.normAt κ b s + M)) =
    Q.normAt κ b s + A.normAt κ b s + L.normAt κ b s + M
  simp only [add_assoc]

/-- A signed second-shell expansion on the generated history. The stronger
spatial and degree reserves are spent on the first spatial trim and the
incoming normalization, and the previous roots are passed as ordered child
choices to the second contraction. -/
theorem KernelChart.generatedSecondRootMajorant_of_shellControl
    (hT : D.loc = .taylor) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell) :
    ∃ κ₀ > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C ≥ (1 : ℝ),
      ∀ (V : JetKernel D.p) (v : ℕ → JetFlowLocalVector) (r : KernelRoots D.p)
        (b R c₁ cΓ x L : ℝ),
        let u₀ := D.generated V v 0
        let u₁ := D.generated V v 1
        let s₀ := infraredScale D.shell 0
        let s₁ := infraredScale D.shell 1
        let θ := Real.sqrt 2 * κ
        let d := fun q : ℝ => 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / q)^2
        let X := L + C * (d (b * R) * x)
        JetKernelTreeShellControl (D.pair u₀.1) θ s₀ c₁ cΓ →
        JetKernelTreeShellControl (D.pair u₁.1) κ s₁ c₁ cΓ →
        0 < b → 1 ≤ R → ‖(1 + KernelChart.z u₁.1)⁻¹‖ ≤ R →
        (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / (b * R)) ≤ 1 →
        0 ≤ x → 0 ≤ L → JetKernel.tsum r.term = D.input u₀.1 u₀.2 →
        (∑' i, (r.term i).normAt θ (b * R) s₀) ≤ ENNReal.ofReal x →
        D.preparedLocalMass u₁.1 κ b s₁ ≤ ENNReal.ofReal L →
        (c₁ / cΓ) * x ≤ 1 → (c₁ / cΓ) * X ≤ 1 →
        let B := r.contract (D.pair u₀.1)
        let W := D.rootInput u₁.1 ((B.map (D.rem 1)).insert (D.oldLocal u₁.1))
        let out := W.contract (D.pair u₁.1)
        JetKernel.tsum B.term = D.step u₀.1 u₀.2 ∧
        JetKernel.tsum W.term = D.input u₁.1 u₁.2 ∧
          (∑' i, (W.term i).normAt κ b s₁) ≤ ENNReal.ofReal X ∧
        JetKernel.tsum out.term = D.step u₁.1 u₁.2 ∧
          (∑' i, (out.term i).normAt κ b (infraredScale D.shell 2)) ≤
            ENNReal.ofReal (d b * X) := by
  obtain ⟨κ₀, hκ₀, H⟩ := D.taylorRem_sum_of_mass hT A hS hD
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκle
  obtain ⟨C, hC, trim⟩ := H κ hκ hκle
  refine ⟨C, hC, ?_⟩
  intro V v r b R c₁ cΓ x L u₀ u₁ s₀ s₁ θ d X P₀ P₁ hb hR hζ res₁ res₀
    hx hL he hr hloc small₀ small₁ B W out
  have hbR : 0 < b * R := mul_pos hb (zero_lt_one.trans_le hR)
  have hscale : s₀ / 2 = s₁ := (infraredScale_succ D.shell 0).symm
  have first := D.preparedFamilyRootMajorant_of_shellControl u₀.1 u₀.2 r P₀ hbR res₀ hx he hr small₀
  have he₀ : JetKernel.tsum B.term = D.step u₀.1 u₀.2 := first.1
  have hB : (∑' i, (B.term i).normAt θ (b * R) s₁) ≤ ENNReal.ofReal (d (b * R) * x) := by
    rw [← hscale]
    exact first.2
  let T := B.map (D.rem 1)
  obtain ⟨hTsum, _, hTmass⟩ := trim 0 (b * R) hbR B (hB.trans_lt ENNReal.ofReal_lt_top)
  have hTbound : (∑' i, (T.term i).normAt κ (b * R) s₁) ≤
      ENNReal.ofReal (C * (d (b * R) * x)) := by
    exact hTmass.trans
      ((mul_le_mul_right hB _).trans_eq (ENNReal.ofReal_mul (zero_le_one.trans hC)).symm)
  have hTcoeff := jetKernelTree_coefficient_summable_all T.term κ (b * R) s₁ hbR P₁.scale_pos
    (hTbound.trans_lt ENNReal.ofReal_lt_top)
  let F := T.insert (D.oldLocal u₁.1)
  have hFsum : JetKernel.tsum F.term = u₁.2 := by
    rw [T.insert_tsum_of_summable _ hTcoeff, hTsum, he₀]
    rfl
  have hFcoeff n a z : Summable (fun i => (F.term i).value n a z) := by
    let f := Sum.elim (fun _ : Unit => (D.oldLocal u₁.1).value n a z)
      (fun i => (T.term i).value n a z)
    have hf : (fun i => (F.term i).value n a z) = f := funext fun i => by
      cases i <;> rfl
    rw [hf]
    exact Summable.sum f (hasSum_fintype _).summable (hTcoeff n a z)
  have hWsum : JetKernel.tsum W.term = D.input u₁.1 u₁.2 := by
    rw [show W = D.rootInput u₁.1 F by rfl, D.rootInput_tsum_of_summable _ _ hFcoeff, hFsum]
  have hCstep : 0 ≤ d (b * R) := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp [d]
    positivity
  have hX : 0 ≤ X := add_nonneg hL (mul_nonneg (zero_le_one.trans hC) (mul_nonneg hCstep hx))
  have hW : (∑' i, (W.term i).normAt κ b s₁) ≤ ENNReal.ofReal X := by
    rw [show W = D.rootInput u₁.1 (T.insert (D.oldLocal u₁.1)) by rfl,
      D.rootInput_insert_mass]
    have hm := ENNReal.tsum_le_tsum fun i : T.Ix =>
      normalize_normAt_le_of_degree_reserve (T.term i) (1 + KernelChart.z u₁.1)
        (κ := κ) hb.le P₁.scale_pos.le hR hζ
    exact (add_le_add hloc (hm.trans hTbound)).trans_eq
      (ENNReal.ofReal_add hL (mul_nonneg (zero_le_one.trans hC) (mul_nonneg hCstep hx))).symm
  have second := D.preparedFamilyRootMajorant_of_shellControl u₁.1 u₁.2 W
    P₁ hb res₁ hX hWsum hW small₁
  exact ⟨he₀, hWsum, hW, second.1, by rw [infraredScale_succ]; exact second.2⟩

end TiltedIsing.Impl.RG.Packet3
