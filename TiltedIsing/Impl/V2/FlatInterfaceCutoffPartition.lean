-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.FlatInterfaceCutoffTVProof
import all TiltedIsing.Impl.V2.FlatInterfaceCutoffLaw
import all TiltedIsing.Impl.V2.FlatInterfaceCutoffCount
import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Flat cutoff partition bounds -/

@[expose] public section

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped Classical ENNReal

namespace TiltedIsing.V2

private noncomputable def flatInterfacePartitionCarrierEquiv (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) : FlatInterfaceLawCarrier n Θ₁ Θ₂ M ≃
      Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂, FlatInterfaceShifts I M :=
  (flatInterfaceLawCarrierEquiv n Θ₁ Θ₂ M).trans
    (flatWallBubbleFreeConfigEquiv n Θ₁ Θ₂ M)

private theorem flatInterfacePartition_shifts_finite {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (M : ℕ) :
    {k : ℤ | FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k}.Finite := by
  obtain ⟨N, hN, hNB⟩ := I.1.2
  obtain ⟨d, hd, hd'⟩ := exists_vertical_crossing n Θ₁ Θ₂ N I.1.1 hN
  apply (Finset.finite_toSet _).subset
  refine Set.Subset.trans ?_
    (interfaceBandShifts_subset_interval n Θ₁ Θ₂ I.1.1
      (M + flatInterfaceTranslateMargin Θ₁ Θ₂) d hd hd')
  intro k hk
  exact flatInterfaceFitsWalls_imp_outerTiltedFit n Θ₁ Θ₂ M I.1.1 k hk

private theorem flatInterfacePartitionENN_eq_finiteCarrier (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) *
        physicalInterfaceBoltzmann β I) =
      ∑' σ : FlatInterfaceLawCarrier n Θ₁ Θ₂ M,
        physicalInterfaceBoltzmann β
          (flatInterfacePartitionCarrierEquiv n Θ₁ Θ₂ M σ).1 := by
  let e := flatInterfacePartitionCarrierEquiv n Θ₁ Θ₂ M
  calc
    _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        ∑' k : FlatInterfaceShifts I M, physicalInterfaceBoltzmann β I := by
      apply tsum_congr
      intro I
      letI : Fintype {k : ℤ // FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k} :=
        (flatInterfacePartition_shifts_finite I M).fintype
      letI : Fintype (FlatInterfaceShifts I M) :=
        Fintype.ofEquiv _ (flatInterfaceShiftsEquivRaw I M).symm
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, flatInterfaceShifts_natCard]
    _ = ∑' p : (Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂, FlatInterfaceShifts I M),
        physicalInterfaceBoltzmann β p.1 := by
      exact (ENNReal.tsum_sigma' (fun p :
        Σ I : PhysicalInterfaceRoot n Θ₁ Θ₂, FlatInterfaceShifts I M =>
          physicalInterfaceBoltzmann β p.1)).symm
    _ = _ := by
      symm
      exact e.tsum_eq (fun p => physicalInterfaceBoltzmann β p.1)

/-- The rooted flat partition is finite because it is the weight sum on the
finite frozen flat carrier. -/
theorem flatInterfacePartitionENN_ne_top (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) *
        physicalInterfaceBoltzmann β I) ≠ ⊤ := by
  classical
  rw [flatInterfacePartitionENN_eq_finiteCarrier]
  letI : Fintype (InterfaceCylinderConfig n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M)) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂
      (flatEnvelope Θ₁ Θ₂ M)).fintype
  letI : Fintype (FlatInterfaceLawCarrier n Θ₁ Θ₂ M) := Fintype.ofFinite _
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro σ hσ
  exact ENNReal.ofReal_ne_top

private theorem flatInterfacePartitionENN_pos_of_margin (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (hmargin : flatInterfaceTranslateMargin Θ₁ Θ₂ + 1 ≤ M) :
    0 < ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) *
        physicalInterfaceBoltzmann β I := by
  obtain ⟨σ, hσ, hNB⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty
    n Θ₁ Θ₂ 1
  let J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ 1 := ⟨⟨σ, hσ⟩, hNB⟩
  let p := physicalInterfaceBandEquiv n Θ₁ Θ₂ 1 J
  let I : PhysicalInterfaceRoot n Θ₁ Θ₂ := p.1
  let k : PhysicalInterfaceBandShifts I 1 := p.2
  have hM : flatInterfaceTranslateMargin Θ₁ Θ₂ ≤ M := by omega
  have hL : 1 ≤ M - flatInterfaceTranslateMargin Θ₁ Θ₂ := by omega
  have hfit : InterfaceFitsBand n Θ₁ Θ₂ I.1.1
      (M - flatInterfaceTranslateMargin Θ₁ Θ₂) k.1 := by
    rcases k.2 with ⟨htop, hbottom⟩
    refine ⟨?_, ?_⟩
    · intro c hc
      have h := htop c hc
      exact h.trans (by exact_mod_cast hL)
    · intro c hc
      have h := hbottom c hc
      have hLreal : (1 : ℝ) ≤
          ((M - flatInterfaceTranslateMargin Θ₁ Θ₂ : ℕ) : ℝ) := by
        exact_mod_cast hL
      have hneg : -((M - flatInterfaceTranslateMargin Θ₁ Θ₂ : ℕ) : ℝ) ≤ -(1 : ℝ) :=
        neg_le_neg hLreal
      have h' : (-1 : ℝ) ≤ interfaceTiltedHeight n Θ₁ Θ₂ c + (k.1 : ℝ) := by
        norm_num at h
        exact h
      exact hneg.trans h'
  have hfitFlat : FlatInterfaceFitsWalls n Θ₁ Θ₂ I.1.1 M k.1 :=
    innerTiltedFit_imp_flatFit n Θ₁ Θ₂ M hM I.1.1 k.1 hfit
  have hshiftsFinite := flatInterfacePartition_shifts_finite I M
  have hcountPos : 0 < flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M := by
    unfold flatInterfaceTranslateCount
    exact (Set.ncard_pos hshiftsFinite).2 ⟨k.1, hfitFlat⟩
  have hterm : 0 <
      (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ≥0∞) *
        physicalInterfaceBoltzmann β I := by
    apply pos_iff_ne_zero.mpr
    apply mul_ne_zero
    · exact_mod_cast (Nat.ne_of_gt hcountPos)
    · unfold physicalInterfaceBoltzmann
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  exact lt_of_lt_of_le hterm (ENNReal.le_tsum
    (f := fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      (flatInterfaceTranslateCount n Θ₁ Θ₂ J.1.1 M : ℝ≥0∞) *
        physicalInterfaceBoltzmann β J) I)

private theorem flatInterfaceMargin_lt_cutoff_eventually
    (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ)
    (M : ℕ+ → ℕ)
    (hM : Tendsto (fun n : ℕ+ => (M n : ℝ) / ((n : ℕ) : ℝ)^2)
      atTop atTop) :
    ∀ᶠ n : ℕ+ in atTop,
      flatInterfaceTranslateMargin (Θ n).1 (Θ n).2 + 1 ≤ M n := by
  let A : ℝ := |θ₁| + |θ₂| + 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hθ₁ : ∀ᶠ n : ℕ+ in atTop,
      (((Θ n).1 : ℕ) : ℝ) / (n : ℕ) < |θ₁| + 1 :=
    hΘ.1.eventually (Iio_mem_nhds
      (lt_of_le_of_lt (le_abs_self θ₁) (by norm_num)))
  have hθ₂ : ∀ᶠ n : ℕ+ in atTop,
      (((Θ n).2 : ℕ) : ℝ) / (n : ℕ) < |θ₂| + 1 :=
    hΘ.2.eventually (Iio_mem_nhds
      (lt_of_le_of_lt (le_abs_self θ₂) (by norm_num)))
  have hwind : ∀ᶠ n : ℕ+ in atTop,
      (((Θ n).1 : ℕ) : ℝ) + ((Θ n).2 : ℕ) < A * (n : ℕ) := by
    filter_upwards [hθ₁, hθ₂] with n h1 h2
    have hn : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have h1' := (div_lt_iff₀ hn).mp h1
    have h2' := (div_lt_iff₀ hn).mp h2
    dsimp [A]
    nlinarith
  have hMlarge : ∀ᶠ n : ℕ+ in atTop,
      (M n : ℝ) / ((n : ℕ) : ℝ)^2 > 1 :=
    hM.eventually_gt_atTop 1
  have hnlarge : ∀ᶠ n : ℕ+ in atTop,
      (⌈2*A + 4⌉₊ : ℕ) < (n : ℕ) :=
    tendsto_PNat_val_atTop_atTop.eventually_gt_atTop ⌈2*A + 4⌉₊
  filter_upwards [hwind, hMlarge, hnlarge] with n hwind hMlarge hnlarge
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hnlargeR : 2*A + 4 < (n : ℝ) := by
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hnlarge)
  have hmargin :
      ((flatInterfaceTranslateMargin (Θ n).1 (Θ n).2 + 1 : ℕ) : ℝ) <
        ((n : ℕ) : ℝ)^2 := by
    rw [flatInterfaceTranslateMargin]
    have hΘ := hwind
    have hndiff : 0 ≤ (n : ℝ) - (2*A + 4) := by linarith [hnlargeR]
    have hmul := mul_nonneg (le_of_lt hnpos) hndiff
    have hn4 : 4 ≤ (n : ℝ) := by linarith [hA, hnlargeR]
    have hquad : 2*A * (n : ℝ) + 3 < (n : ℝ)^2 := by nlinarith
    have hsumCast :
        (((Θ n).1 : ℕ) + ((Θ n).2 : ℕ) : ℝ) < A * (n : ℝ) := by
      exact_mod_cast hΘ
    norm_num [flatInterfaceTranslateMargin]
    push_cast
    nlinarith
  have hMgt : (n : ℝ)^2 < (M n : ℝ) := by
    have hn2 : 0 < (n : ℝ)^2 := by positivity
    exact (one_lt_div hn2).mp hMlarge
  have hNat : flatInterfaceTranslateMargin (Θ n).1 (Θ n).2 + 1 < M n := by
    exact_mod_cast (lt_trans hmargin hMgt)
  omega

/-- Along every admissible winding and superquadratic cutoff, the root partition
is finite and both flat partition side conditions eventually hold. -/
theorem flatInterfacePartitionBounds_eventually :
    ∃ b : ℝ, ∀ β : ℝ, 0 < β → b ≤ β →
      ∀ θ₁ θ₂ : ℝ, ∀ Θ : ℕ+ → ℕ+ × ℕ+,
        IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ M : ℕ+ → ℕ,
        Tendsto (fun n : ℕ+ => (M n : ℝ) / ((n : ℕ) : ℝ)^2) atTop atTop →
        ∀ᶠ n : ℕ+ in atTop,
          3 ≤ (n : ℕ) ∧ ∀ hn : 3 ≤ (n : ℕ),
          physicalInterfaceRootPartitionENN
            TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn
              (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
              (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2) ≠ ⊤ ∧
          (∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
            (flatInterfaceTranslateCount n (Θ n).1 (Θ n).2 I.1.1 (M n) : ℝ≥0∞) *
              physicalInterfaceBoltzmann β I) ≠ 0 ∧
          (∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
            (flatInterfaceTranslateCount n (Θ n).1 (Θ n).2 I.1.1 (M n) : ℝ≥0∞) *
              physicalInterfaceBoltzmann β I) ≠ ⊤ := by
  obtain ⟨b, hroot⟩ := physicalInterfaceLaw_rootedFiniteness
    TiltedIsing.Impl.Interface.emptyInterfacePerturbation
  refine ⟨b, ?_⟩
  intro β hβ hβb θ₁ θ₂ Θ hΘ M hM
  have hmargin := flatInterfaceMargin_lt_cutoff_eventually θ₁ θ₂ Θ hΘ M hM
  filter_upwards [hmargin, eventually_ge_atTop (3 : ℕ+)] with n hmargin hn
  have hn' : 3 ≤ (n : ℕ) := hn
  have hrootTop : physicalInterfaceRootPartitionENN
      TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn'
        (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
        (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2) ≠ ⊤ := by
    change (∑' I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2,
      TiltedIsing.Impl.Interface.interfacePerturbedWeight
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn'
        (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
        (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2) I.1) ≠ ⊤
    exact hroot hn' (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
      (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2) β hβb
  have hflatPos := flatInterfacePartitionENN_pos_of_margin β n
    (Θ n).1 (Θ n).2 (M n) (by omega)
  have hflatTop := flatInterfacePartitionENN_ne_top β n
    (Θ n).1 (Θ n).2 (M n)
  exact ⟨hn', fun _ => ⟨hrootTop, hflatPos.ne', hflatTop⟩⟩

end TiltedIsing.V2

end
