-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # Periodizing absolute-position source rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Project all positions of a sourced row to the quotient, keeping the
source locations fixed. The summand is evaluated on the complete absolute
lift, so this also periodizes the coefficient after multiplying by the
physical leg phases. -/
@[expose] noncomputable def hmsosSampledShell_absolutePeriodization
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (K : (Fin n → ℤ × ℤ) → ℂ) (x : Fin n → Q[Γ]) : ℂ :=
  ∑' z : {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}, K z.val

/-- In one quotient fibre, the rooted relative coordinates and the
absolute lift of the chosen anchor are independent. The absolute lift
is part of the sourced coefficient, even at fixed relative coordinates
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def hmsosSampledShell_absoluteFibreEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin n → Q[Γ]) (pin : Fin n) :
    {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i} ≃
      {a : ℤ × ℤ // (a : Q[Γ]) = x pin} ×
        {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i - x pin} where
  toFun z := (⟨z.val pin, z.property pin⟩,
    ⟨fun i => z.val i - z.val pin, sub_self _, fun i => by
      rw [QuotientAddGroup.mk_sub, z.property i, z.property pin]⟩)
  invFun p := ⟨fun i => p.2.val i + p.1.val, fun i => by
    rw [QuotientAddGroup.mk_add, p.2.property.2 i, p.1.property, sub_add_cancel]⟩
  left_inv z := Subtype.ext (funext fun _ => sub_add_cancel _ _)
  right_inv := by
    rintro ⟨a, y⟩
    apply Prod.ext
    · apply Subtype.ext
      change y.val pin + a.val = a.val
      rw [y.property.1, zero_add]
    · apply Subtype.ext
      funext i
      change y.val i + a.val - (y.val pin + a.val) = y.val i
      rw [y.property.1, zero_add, add_sub_cancel_right]

set_option backward.isDefEq.respectTransparency false in
/-- The complete all-position mass bounds the signed quotient row while
allowing the root lift to be summed separately. The signed summand
still depends on that root lift (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_absolutePeriodization_eq_anchorSum
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin n → Q[Γ]) (pin : Fin n)
    (K : (Fin n → ℤ × ℤ) → ℂ) (hK : Summable (fun z => ‖K z‖)) :
    let A := {a : ℤ × ℤ // (a : Q[Γ]) = x pin}
    let Y := {y : Fin n → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : Q[Γ]) = x i - x pin}
    let F (a : A) (y : Y) := K (fun i => y.val i + a.val)
    Summable (fun p : A × Y => ‖F p.1 p.2‖) ∧
      hmsosSampledShell_absolutePeriodization Γ K x = ∑' a, ∑' y, F a y := by
  intro A Y F
  let e := hmsosSampledShell_absoluteFibreEquiv Γ x pin
  let X := {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
  have hX : Summable (fun z : X => ‖K z.val‖) :=
    hK.comp_injective Subtype.val_injective
  have hF : Summable (fun p : A × Y => ‖F p.1 p.2‖) := e.symm.summable_iff.mpr hX
  refine ⟨hF, ?_⟩
  unfold hmsosSampledShell_absolutePeriodization
  calc
    _ = ∑' p : A × Y, F p.1 p.2 := (e.symm.tsum_eq (fun z => K z.val)).symm
    _ = _ := hF.of_norm.tsum_prod

/-- Periodizing a sourced row costs no factor of the torus volume in the
full position mass. An arbitrary nonnegative quotient weight can be
used if it is dominated by the weight of every lift (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_absolutePeriodization_weightedMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ}
    (K : (Fin n → ℤ × ℤ) → ℂ) (hK : Summable (fun z => ‖K z‖))
    (W : (Fin n → Q[Γ]) → ℝ) (L : (Fin n → ℤ × ℤ) → ℝ)
    (hW : ∀ x, 0 ≤ W x)
    (hWL : ∀ z, W (fun i => (z i : Q[Γ])) ≤ L z)
    (hL : Summable fun z => L z * ‖K z‖) :
    (∑ x, W x * ‖hmsosSampledShell_absolutePeriodization Γ K x‖) ≤
      ∑' z, L z * ‖K z‖ := by
  let pr (z : Fin n → ℤ × ℤ) : Fin n → Q[Γ] := fun i => z i
  let X (x : Fin n → Q[Γ]) := {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
  let e : (Σ x, X x) ≃ (Fin n → ℤ × ℤ) :=
    (Equiv.sigmaCongrRight (fun _ => Equiv.subtypeEquivRight fun _ => funext_iff.symm)).trans
      (Equiv.sigmaFiberEquiv pr)
  let f (z : Fin n → ℤ × ℤ) := L z * ‖K z‖
  have hsum (x : Fin n → Q[Γ]) : Summable (fun z : X x => f z.val) :=
    hL.comp_injective Subtype.val_injective
  calc
    _ ≤ ∑ x, ∑' z : X x, f z.val := by
      apply Finset.sum_le_sum
      intro x _
      have hrow : Summable (fun z : X x => ‖K z.val‖) :=
        hK.comp_injective Subtype.val_injective
      refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hrow) (hW x)).trans ?_
      rw [← tsum_mul_left]
      exact (hrow.mul_left _).tsum_le_tsum (fun z => by
        have hz : pr z.val = x := funext z.property
        change W x * ‖K z.val‖ ≤ L z.val * ‖K z.val‖
        have h := hWL z.val
        change W (pr z.val) ≤ L z.val at h
        rw [hz] at h
        exact mul_le_mul_of_nonneg_right h (norm_nonneg (K z.val))) (hsum x)
    _ = _ := by
      let g (z : Σ x, X x) := f z.2.val
      have he : f ∘ e = g := rfl
      have h : Summable g := he ▸ e.summable_iff.mpr hL
      calc
        _ = ∑' x, ∑' z : X x, f z.val := by rw [tsum_fintype]
        _ = ∑' z, g z := (h.tsum_sigma' hsum).symm
        _ = _ := (congrArg tsum he.symm).trans (e.tsum_eq f)

/-- Read the periodized absolute source coefficient with any finite
quotient exterior word. The same exterior word occurs on every lift of
its quotient positions. The Fourier substitution and the active
projection can be included in that word (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_absolutePeriodization_readout
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (K : (Fin n → ℤ × ℤ) → ℂ) (hK : Summable (fun z => ‖K z‖))
    (word : (Fin n → Q[Γ]) → V) :
    let read (z : Fin n → ℤ × ℤ) := K z • word (fun i => (z i : Q[Γ]))
    Summable (fun z => ‖read z‖) ∧
      (∑ x, hmsosSampledShell_absolutePeriodization Γ K x • word x) = ∑' z, read z := by
  intro read
  let pr (z : Fin n → ℤ × ℤ) : Fin n → Q[Γ] := fun i => z i
  let X (x : Fin n → Q[Γ]) := {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
  let e : (Σ x, X x) ≃ (Fin n → ℤ × ℤ) :=
    (Equiv.sigmaCongrRight (fun _ => Equiv.subtypeEquivRight fun _ => funext_iff.symm)).trans
      (Equiv.sigmaFiberEquiv pr)
  let row (v : Σ x, X x) := K v.2.val • word v.1
  have hread : read ∘ e = row := by
    funext v
    change K v.2.val • word (pr v.2.val) = K v.2.val • word v.1
    rw [show pr v.2.val = v.1 from funext v.2.property]
  have hrow (x : Fin n → Q[Γ]) : Summable (fun z : X x => ‖K z.val‖) :=
    hK.comp_injective Subtype.val_injective
  have hfibre (x : Fin n → Q[Γ]) : Summable (fun z : X x => ‖row ⟨x, z⟩‖) := by
    simpa only [row, norm_smul] using (hrow x).mul_right ‖word x‖
  have hs : Summable (fun p => ‖row p‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hfibre, Summable.of_finite⟩
  have hcomp : Summable ((fun z => ‖read z‖) ∘ e) := by
    change Summable (fun v => ‖(read ∘ e) v‖)
    rw [hread]
    exact hs
  refine ⟨e.summable_iff.mp hcomp, ?_⟩
  calc
    _ = ∑ x, ∑' z : X x, row ⟨x, z⟩ := by
      apply Finset.sum_congr rfl
      intro x _
      exact ((hrow x).of_norm.tsum_smul_const (word x)).symm
    _ = ∑' v, row v := by rw [hs.of_norm.tsum_sigma' (fun x => (hfibre x).of_norm), tsum_fintype]
    _ = _ := (congrArg tsum hread.symm).trans (e.tsum_eq read)

/-- The torus BBF diameter weight is dominated by the planar weight
at each lift. Thus the all-position shell mass of the periodized kernel
has the same numerical bound in the actual shell weights
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_absolutePeriodization_shellMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ}
    (K : (Fin n → ℤ × ℤ) → ℂ) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hK : Summable (fun z => jetPositionWeight κ s z * ‖K z‖)) :
    (∑ x, finiteVolumeJetBBFPositionWeight Γ κ s x *
      ‖hmsosSampledShell_absolutePeriodization Γ K x‖) ≤
      ∑' z, jetPositionWeight κ s z * ‖K z‖ := by
  have hplain : Summable (fun z => ‖K z‖) := by
    refine hK.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
    have hw : 1 ≤ jetPositionWeight κ s z :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    exact le_mul_of_one_le_left (norm_nonneg _) hw
  refine hmsosSampledShell_absolutePeriodization_weightedMass_le Γ K hplain
    (finiteVolumeJetBBFPositionWeight Γ κ s) (jetPositionWeight κ s)
    (fun _ => Real.exp_nonneg _) (fun z => ?_) hK
  unfold finiteVolumeJetBBFPositionWeight jetPositionWeight
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (finiteVolumeJetDiameter_le_lift Γ z) hs)

end TiltedIsing.Impl.Transfer

end
