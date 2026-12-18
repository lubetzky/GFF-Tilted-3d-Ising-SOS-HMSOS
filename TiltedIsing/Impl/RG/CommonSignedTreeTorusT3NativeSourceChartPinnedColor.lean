-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorSum

/-! # Weighted colour datum with one scale area per additional sourced child -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped InnerProductSpace
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The selected output at the half scale retains the area gain of every
additional sourced child. Its incoming colour masses and all factorials
are the same as for the ordinary sourced chart estimate. -/
theorem JetKernelOneStepColorDatum.sourcedChart_norm_le_of_point
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (tw : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htw : ∀ w z, ‖tw w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ ρ s cΓ lam P : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hlam : 0 ≤ lam) (hP : 0 ≤ P)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (hPoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (ζ : ℂ) (hζ : ζ ≠ 0) (c : Fin (r + 1) → SourcedBBFChild Γ)
    (root : Fin (r + 1)) (hroot : (c root).IsSourced)
    {mOut : ℕ} (eOut : Fin mOut → Q[Γ])
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (c i).src) :
    let pins := (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root}).filter
      (fun i => (c i.val).IsSourced)
    let lineCost := (s ^ 2 * P) ^ pins.card * lam ^ (r - pins.card)
    ‖d.sourcedChart Γ tw eOut κ ρ s cΓ hρ hs ζ g c‖ ≤
      (4 * lineCost / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => d.degree i + 2 - d.retained i)) : ℝ) *
        (∏ i, (1 / Real.sqrt (2 * ‖ζ‖)) ^ (d.retained i) *
          (Real.sqrt cΓ / ρ) ^ (d.degree i + 2 - d.retained i)) *
        ∏ i, (c i).colorMass (d.degree i) (d.color i) := by
  intro pins lineCost
  set A := 1 / Real.sqrt (2 * ‖ζ‖)
  set T := Real.sqrt cΓ / ρ
  let K := fun i => (c i).kernel tw κ s (d.degree i) (d.color i) (d.length i)
  let pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length :=
    fun i => Fin.cast (d.length i).symm ⟨0, by omega⟩
  let factor := 4 / ((r + 1).factorial : ℝ) * A ^ d.external * T ^ (2 * d.pairs)
  have hchart := sourcedBBFRescaledDatumChart_norm_le (q := d.pairs) Γ eOut κ ρ s cΓ hκ hρ hs hcΓ ζ hζ
    d.nonconstant d.external_even d.family g K
  let N (i : Fin (r + 1)) :=
    ((d.degree i + 2).factorial : ℝ) * (c i).colorMass (d.degree i) (d.color i)
  let bulk i := (c i).ahat tw κ s (d.degree i) (d.color i) (d.length i) (pivot i)
  have hN i : 0 ≤ N i :=
    mul_nonneg (Nat.cast_nonneg _) (SourcedBBFChild.colorMass_nonneg _ _ _)
  have hMass (i : Fin (r + 1)) (hi : (c i).IsSourced) :
      (∑ y : {y : Fin (d.family.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        ∑ t : Q[Γ], (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
          (Sum.elim (c i).src (fun j => (y.val j).2 + t)))) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖) ≤ N i := by
    have hh := SourcedBBFChild.abs_mass tw κ s hs (c i) hi (d.degree i) (d.color i)
      (d.length i) (pivot i)
    rw [tsum_fintype, Fintype.sum_prod_type] at hh
    exact hh.le
  have hPin (i : pins) : (c i.val.val).IsSourced := (Finset.mem_filter.mp i.property).2
  have hdatum := sourcedJetBBF_datum_norm_le_of_mixedProfiles
    (q := d.pairs) (n := d.external) Γ d.family g ht κ s lam P hκ hs hlam hP hgl hPoint
    (fun i => (c i).src) eOut hOut U V hg hU hV
    (fun i => (d.length i).symm ▸ d.even i)
    factor (by dsimp [factor, A, T]; positivity) K root pivot pins bulk N hN
    (fun i _ y t => SourcedBBFChild.ahat_dom tw κ s (c i.val) (d.degree i.val) (d.color i.val)
      (d.length i.val) (pivot i.val) y t)
    (fun i _ => by
      have hh := SourcedBBFChild.ahat_tsum tw htw κ s hs (c i.val) (d.degree i.val)
        (d.color i.val) (d.length i.val) (pivot i.val)
      rw [tsum_fintype] at hh
      exact hh.le)
    (fun i => hMass i.val.val (hPin i)) (hMass root hroot)
  have hdegree : ∑ i, (d.degree i + 2 - d.retained i) = 2 * d.pairs := by
    have hret (i : Fin (r + 1)) : d.retained i ≤ d.degree i + 2 := by
      rw [← (d.selection i).property, ← Fintype.card_fin (n := d.degree i + 2)]
      exact Finset.card_le_univ _
    have hsum : (∑ i, (d.degree i + 2 - d.retained i)) + ∑ i, d.retained i =
        ∑ i, (d.degree i + 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hret i))
    rw [← d.external_eq, d.total_degree] at hsum
    omega
  have hfactor : (∏ i, A ^ d.retained i * T ^ (d.degree i + 2 - d.retained i)) =
      A ^ d.external * T ^ (2 * d.pairs) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      ← d.external_eq, hdegree]
  have hfact : (∏ i, ((d.family.words i).length.factorial : ℝ)) =
      ∏ i, ((d.degree i + 2).factorial : ℝ) :=
    Finset.prod_congr rfl (fun i _ => by rw [d.length i])
  have hfpos : (0 : ℝ) < ∏ i, ((d.degree i + 2).factorial : ℝ) :=
    Finset.prod_pos (fun i _ => by positivity)
  refine (hchart.trans hdatum).trans_eq ?_
  have hCount :
      Nat.card (JetKernelOneStepAssignedWickTrees (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) =
      Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i)) :=
    congrArg (fun f => Nat.card (JetKernelOneStepAssignedWickTrees f)) (funext d.capacity)
  change (factor / ∏ i, ((d.family.words i).length.factorial : ℝ)) *
    ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
      Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
      ((∏ i, N i) * lineCost)) =
    (4 * lineCost / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun i => d.degree i + 2 - d.retained i)) : ℝ) *
      (∏ i, A ^ d.retained i * T ^ (d.degree i + 2 - d.retained i)) *
      ∏ i, (c i).colorMass (d.degree i) (d.color i)
  rw [hCount, hfact, hfactor]
  simp only [N, Finset.prod_mul_distrib]
  dsimp only [factor]
  field_simp

end TiltedIsing.Impl.RG
