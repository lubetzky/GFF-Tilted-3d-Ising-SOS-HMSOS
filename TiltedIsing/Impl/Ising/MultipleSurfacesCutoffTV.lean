-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PairRemovalAggregate
public import TiltedIsing.Impl.Erasure.StepsCount
public import TiltedIsing.Impl.Models.Basic

import Mathlib.Tactic

/-!
# Cutoff and total-variation step for multiple Ising surfaces

This module proves the joint-height-cutoff and conditioning clauses of
`prop:ising-multiple-surfaces` (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]), followed by its
aggregate source proposition (Proposition 2.10 [`prop:ising-multiple-surfaces`]). The finite-volume law is represented by its Gibbs
atom masses on the finite configuration carrier; total variation uses one half of the finite
sum of absolute atom-mass differences.
-/

@[expose] public section

open TiltedIsing.Impl.Tetris Filter Topology

namespace TiltedIsing.Impl.Ising

/-- The joint height cutoff `M_n = ceil(exp(n^2)` of `eq:ising-height-cutoff`
(eq. (1.2) [`eq:ising-height-cutoff`]; the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
noncomputable def multipleSurfacesCutoff (n : ℕ+) : ℕ :=
  ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊

/-- The Gibbs mass of a finite-cylinder configuration at inverse temperature `β`.
(Definition 1.1 [`def:3dIsing`]; Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
noncomputable def multipleSurfacesGibbsMass (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (σ : PairRemovalConfig n Θ₁ Θ₂ M) : ℝ :=
  Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ)) /
    pairRemovalPartitionFunction n Θ₁ Θ₂ M β

/-- The unnormalized weight of configurations with precisely one end-separating surface.
(Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
noncomputable def multipleSurfacesKOneWeight
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) : ℝ := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ σ ∈ (Finset.univ : Finset (PairRemovalConfig n Θ₁ Θ₂ M)).filter
      (fun σ => TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1),
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))

/-- The finite Gibbs law conditioned on `K=1`, written as its atom-mass function. The
nonemptiness proof is internal to the source-facing theorem. -/
noncomputable def multipleSurfacesConditionalMass
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (hK : 0 < multipleSurfacesKOneWeight n Θ₁ Θ₂ M β)
    (σ : PairRemovalConfig n Θ₁ Θ₂ M) : ℝ := by
  classical
  exact if TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1 then
      Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ)) /
        multipleSurfacesKOneWeight n Θ₁ Θ₂ M β
    else 0

/-- Total variation between two finite laws on the configuration carrier. -/
noncomputable def multipleSurfacesTV
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (hK : 0 < multipleSurfacesKOneWeight n Θ₁ Θ₂ M β) : ℝ := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact (1 / 2 : ℝ) * ∑ σ : PairRemovalConfig n Θ₁ Θ₂ M,
    |multipleSurfacesGibbsMass n Θ₁ Θ₂ M β σ -
      multipleSurfacesConditionalMass n Θ₁ Θ₂ M β hK σ|

private theorem sameSpinComponent_of_quot_eq
    (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) {a b : ℤ × ℤ × ℤ}
    (h : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) a = Quot.mk _ b) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ a b := by
  letI : Setoid (ℤ × ℤ × ℤ) := {
    r := TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
    iseqv := {
      refl := fun _ => Relation.ReflTransGen.refl
      symm := by
        intro a b h
        exact TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ h
      trans := by
        intro a b c h₁ h₂
        exact Relation.ReflTransGen.trans h₁ h₂
    }
  }
  change Quotient.mk _ a = Quotient.mk _ b at h
  exact Quotient.exact h

private theorem bubblePath_to_sameSpinComponent
    (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) (c d : ℤ × ℤ × ℤ)
    (h : Relation.ReflTransGen (fun a b => StarAdj a b ∧ σ b = σ c) c d) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hprev hstep ih =>
      have ha : σ a = σ c := by
        induction hprev with
        | refl => rfl
        | @tail a' b' _ hstep' ih' => exact hstep'.2
      exact Relation.ReflTransGen.trans ih
        (.single ⟨ha.trans hstep.2.symm, Or.inl hstep.1⟩)

/-- A bubble-free finite-cylinder configuration has one end-separating component.
The end-connectedness in `IsBubbleFree` leaves only the lower and upper spin components in the
phase graph, and its simple tree path therefore has one edge. -/
private theorem endSeparatingCount_eq_one_of_bubbleFree
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hfree : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ.1) :
    TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1 := by
  classical
  let V := Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1
  let lo : V := Quot.mk _ (0, 0,
    -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : V := Quot.mk _ (0, 0, (M : ℤ) + 1)
  have hwell := TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2
  have hlo : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) :=
    TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M
  have hhi : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (0, 0, (M : ℤ) + 1) :=
    TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M
  have hloSpin := σ.2.2.1 _ hlo
  have hhiSpin := σ.2.2.2 _ hhi
  have hsame_spin {a b : ℤ × ℤ × ℤ}
      (hab : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1 a b) : σ.1 a = σ.1 b := by
    induction hab with
    | refl => rfl
    | @tail a b hpath hstep ih =>
        exact ih.trans hstep.1
  have hends_distinct : lo ≠ hi := by
    intro hEq
    dsimp [lo, hi] at hEq
    have hrel : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1
        (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
        (0, 0, (M : ℤ) + 1) :=
      sameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ.1 hEq
    have hsame := hsame_spin hrel
    rw [hloSpin, hhiSpin] at hsame
    cases hsame
  have hvertex : ∀ C : V, C = lo ∨ C = hi := by
    intro C
    change Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) at C
    obtain ⟨c, hc⟩ := Quot.exists_rep C
    subst C
    obtain ⟨d, hpath, hend⟩ := hfree c
    have hpath_component := bubblePath_to_sameSpinComponent n Θ₁ Θ₂ σ.1 c d hpath
    cases hc : σ.1 c with
    | true =>
        have hd : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d := by
          simpa [hc] using hend
        have hdl := hwell.1 d hd
        apply Or.inl
        apply Quot.sound
        exact Relation.ReflTransGen.trans hpath_component hdl
    | false =>
        have hd : TiltedIsing.InTopSlab n Θ₁ Θ₂ M d := by
          simpa [hc] using hend
        have hdu := hwell.2.1 d hd
        apply Or.inr
        apply Quot.sound
        exact Relation.ReflTransGen.trans hpath_component hdu
  let f : Fin 2 → V := fun i => if i.val = 0 then lo else hi
  have hf : Function.Surjective f := by
    intro C
    rcases hvertex C with hC | hC
    · refine ⟨0, ?_⟩
      simpa [f] using hC.symm
    · refine ⟨1, ?_⟩
      simpa [f] using hC.symm
  letI : Finite V := hwell.2.2.2.1
  letI : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card V ≤ 2 := by
    simpa using Fintype.card_le_of_surjective f hf
  have htree := hwell.2.2.1
  let p := Classical.choose (htree.existsUnique_path lo hi)
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  have hlen : p.length = 1 := by
    have hsupport := hp.support_nodup.length_le_card.trans hcard
    rw [p.length_support] at hsupport
    have hpos : 0 < p.length := by
      have hodd := hwell.2.2.2.2.2.2.1 p hp
      exact hodd.pos
    omega
  rw [TiltedIsing.Impl.Erasure.endSeparatingCount_eq_path_length]
  change p.length = 1
  exact hlen

/-- The `K=1` sector has positive Gibbs weight for every finite tilted cylinder.
The canonical bubble-free configuration supplied by the finite Ising carrier lies in this
sector. -/
theorem multipleSurfacesKOneWeight_pos
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) :
    0 < multipleSurfacesKOneWeight n Θ₁ Θ₂ M β := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  obtain ⟨σ, hσ, hfree⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
  let s : PairRemovalConfig n Θ₁ Θ₂ M := ⟨σ, hσ⟩
  have hK : TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M s = 1 :=
    endSeparatingCount_eq_one_of_bubbleFree n Θ₁ Θ₂ M s hfree
  unfold multipleSurfacesKOneWeight
  apply Finset.sum_pos
  · intro τ hτ
    exact Real.exp_pos _
  · exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩⟩

/-- A representative in the finite cylinder's quotient carrier is indexed by a point in the
fundamental horizontal cell, a bounded vertical coordinate, and one of the three orientations.
The extra height in this carrier is `O(M + Θ₁ + Θ₂)`; under compact slopes it is `O(M+n)`. -/
private def multipleSurfacesBoxBond (n : ℕ+) (H : ℕ)
    (u : Fin (n : ℕ) × Fin (n : ℕ) × Fin (2 * H + 1) × Fin 3) :
    TiltedIsing.Impl.Tetris.Bond :=
  ((((u.1.val : ℕ) : ℤ), (((u.2.1.val : ℕ) : ℤ),
    ((u.2.2.1.val : ℕ) : ℤ) - (H : ℤ))), u.2.2.2)

/-- Literal quotient-cylinder volume bound by the finite representative box. -/
private theorem pairRemovalCylinderVolume_le_box
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    pairRemovalCylinderVolume n Θ₁ Θ₂ M ≤
      (n : ℕ) * (n : ℕ) *
        (2 * (M + 2 * (Θ₁ : ℕ) + 2 * (Θ₂ : ℕ) + 2) + 1) * 3 := by
  classical
  let H : ℕ := M + 2 * (Θ₁ : ℕ) + 2 * (Θ₂ : ℕ) + 2
  let Carrier := FiniteCylinderPlaquette n Θ₁ Θ₂ M
  let Box := Fin (n : ℕ) × Fin (n : ℕ) × Fin (2 * H + 1) × Fin 3
  letI : Finite Carrier := finiteCylinderPlaquette_finite n Θ₁ Θ₂ M
  letI : Fintype Carrier := Fintype.ofFinite Carrier
  have hheight : cylinderPlaquetteHeightBound Θ₁ Θ₂ M = (H : ℤ) := by
    simp [cylinderPlaquetteHeightBound, H]
  have hboxRepresentative (u : Box) :
      multipleSurfacesBoxBond n H u ∈ cylinderPlaquetteRepresentativeSet n Θ₁ Θ₂ M := by
    rcases u with ⟨x, y, z, i⟩
    change 0 ≤ ((x.val : ℕ) : ℤ) ∧ ((x.val : ℕ) : ℤ) < ((n : ℕ) : ℤ) ∧
      0 ≤ ((y.val : ℕ) : ℤ) ∧ ((y.val : ℕ) : ℤ) < ((n : ℕ) : ℤ) ∧
      -cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤
        ((z.val : ℕ) : ℤ) - (H : ℤ) ∧
      ((z.val : ℕ) : ℤ) - (H : ℤ) ≤ cylinderPlaquetteHeightBound Θ₁ Θ₂ M
    rw [hheight]
    have hx : ((x.val : ℕ) : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast x.isLt
    have hy : ((y.val : ℕ) : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast y.isLt
    have hz0 : (0 : ℤ) ≤ ((z.val : ℕ) : ℤ) := Int.natCast_nonneg _
    have hzlt : ((z.val : ℕ) : ℤ) < ((2 * H + 1 : ℕ) : ℤ) := by
      exact_mod_cast z.isLt
    constructor
    · exact Int.natCast_nonneg _
    · constructor
      · exact hx
      · constructor
        · exact Int.natCast_nonneg _
        · constructor
          · exact hy
          · constructor <;> omega
  let boxMap (u : Box) : Carrier := by
    refine ⟨Quot.mk (periodPlaquetteSetoid n Θ₁ Θ₂)
      (multipleSurfacesBoxBond n H u), ?_⟩
    exact ⟨multipleSurfacesBoxBond n H u, hboxRepresentative u, rfl⟩
  have hboxMap_surj : Function.Surjective boxMap := by
    intro q
    rcases q.2 with ⟨b, hb, hq⟩
    rcases b with ⟨⟨x, y, z⟩, i⟩
    rcases hb with ⟨hx0, hxn, hy0, hyn, hzlo, hzhi⟩
    rw [hheight] at hzlo hzhi
    have hxlt : x.toNat < (n : ℕ) := by
      have hn : (n : ℕ) ≠ 0 := Nat.ne_of_gt n.pos
      exact (Int.toNat_lt_of_ne_zero hn).2 hxn
    have hylt : y.toNat < (n : ℕ) := by
      have hn : (n : ℕ) ≠ 0 := Nat.ne_of_gt n.pos
      exact (Int.toNat_lt_of_ne_zero hn).2 hyn
    let ix : Fin (n : ℕ) := ⟨x.toNat, hxlt⟩
    let iy : Fin (n : ℕ) := ⟨y.toNat, hylt⟩
    have hz0 : (0 : ℤ) ≤ z + (H : ℤ) := by
      have h := add_le_add_right hzlo (H : ℤ)
      simpa [add_comm] using h
    have hzlt : z + (H : ℤ) < ((2 * H + 1 : ℕ) : ℤ) := by
      have h := add_le_add_right hzhi (H : ℤ)
      have hsum : z + (H : ℤ) ≤ (H : ℤ) + (H : ℤ) := by
        simpa [add_comm, add_left_comm, add_assoc] using h
      have hcast : ((2 * H + 1 : ℕ) : ℤ) =
          (H : ℤ) + (H : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      omega
    have hznat : (z + (H : ℤ)).toNat < 2 * H + 1 := by
      have hn : (2 * H + 1 : ℕ) ≠ 0 := by omega
      exact (Int.toNat_lt_of_ne_zero hn).2 hzlt
    let iz : Fin (2 * H + 1) := ⟨(z + (H : ℤ)).toNat, hznat⟩
    let u : Box := (ix, iy, iz, i)
    have hxEq : ((ix.val : ℕ) : ℤ) = x := by
      simp [ix, Int.toNat_of_nonneg hx0]
    have hyEq : ((iy.val : ℕ) : ℤ) = y := by
      simp [iy, Int.toNat_of_nonneg hy0]
    have hzEq : ((iz.val : ℕ) : ℤ) - (H : ℤ) = z := by
      simp [iz, Int.toNat_of_nonneg hz0]
    have hbond : multipleSurfacesBoxBond n H u = ((x, y, z), i) := by
      apply Prod.ext
      · apply Prod.ext
        · exact hxEq
        · apply Prod.ext
          · exact hyEq
          · exact hzEq
      · rfl
    refine ⟨u, ?_⟩
    apply Subtype.ext
    change Quot.mk (periodPlaquetteSetoid n Θ₁ Θ₂)
        (multipleSurfacesBoxBond n H u) = q.val
    rw [hbond]
    exact hq
  have hvol : pairRemovalCylinderVolume n Θ₁ Θ₂ M ≤
      (pairRemovalCylinderRoots n Θ₁ Θ₂ M).card := by
    unfold pairRemovalCylinderVolume pairRemovalCylinderBondRoots
    exact Finset.card_filter_le _ _
  have hroots : (pairRemovalCylinderRoots n Θ₁ Θ₂ M).card ≤ Fintype.card Carrier := by
    unfold pairRemovalCylinderRoots
    calc
      (Finset.univ.image (fun q : Carrier => q.1)).card ≤ Finset.univ.card :=
        Finset.card_image_le
      _ = Fintype.card Carrier := Finset.card_univ
  have hcarrier : Fintype.card Carrier ≤ Fintype.card Box :=
    Fintype.card_le_of_surjective boxMap hboxMap_surj
  have hboxCard : Fintype.card Box =
      (n : ℕ) * (n : ℕ) * (2 * H + 1) * 3 := by
    simp [Box, Nat.mul_assoc]
  calc
    pairRemovalCylinderVolume n Θ₁ Θ₂ M ≤
        (pairRemovalCylinderRoots n Θ₁ Θ₂ M).card := hvol
    _ ≤ Fintype.card Carrier := hroots
    _ ≤ Fintype.card Box := hcarrier
    _ = (n : ℕ) * (n : ℕ) * (2 * H + 1) * 3 := hboxCard

/-- The two macroscopic slopes at transverse size `n`.
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
@[expose] noncomputable def multipleSurfacesSlope (n Θ₁ Θ₂ : ℕ+) : ℝ × ℝ :=
  ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ))

/-- A compact positive range of slopes, as in `prop:ising-multiple-surfaces`
(Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
def IsCompactPositiveSlopeSet (S : Set (ℝ × ℝ)) : Prop :=
  IsCompact S ∧ ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2

/-- The compact-slope prefactor obtained from the literal cylinder volume bound. -/
noncomputable def multipleSurfacesCutoffPrefactor (A : ℕ) (C : ℝ) : ℝ :=
  C * (9 * ((3 * (8 * A + 7) : ℕ) : ℝ) ^ 2)

private theorem compactSlope_component_bound (S : Set (ℝ × ℝ))
    (hS : IsCompactPositiveSlopeSet S) :
    ∃ A : ℕ, 0 < A ∧ ∀ n Θ₁ Θ₂,
      multipleSurfacesSlope n Θ₁ Θ₂ ∈ S →
      (Θ₁ : ℕ) ≤ A * (n : ℕ) ∧ (Θ₂ : ℕ) ≤ A * (n : ℕ) := by
  obtain ⟨B₁, hB₁⟩ := hS.1.bddAbove_image continuous_fst.continuousOn
  obtain ⟨B₂, hB₂⟩ := hS.1.bddAbove_image continuous_snd.continuousOn
  let A : ℕ := Nat.ceil (max B₁ B₂) + 1
  have hBA₁ : B₁ ≤ (A : ℝ) := by
    dsimp [A]
    have hceil : max B₁ B₂ ≤ (Nat.ceil (max B₁ B₂) : ℝ) := Nat.le_ceil _
    have hnat : Nat.ceil (max B₁ B₂) ≤ Nat.ceil (max B₁ B₂) + 1 := by omega
    exact le_trans (le_trans (le_max_left _ _) hceil) (by exact_mod_cast hnat)
  have hBA₂ : B₂ ≤ (A : ℝ) := by
    dsimp [A]
    have hceil : max B₁ B₂ ≤ (Nat.ceil (max B₁ B₂) : ℝ) := Nat.le_ceil _
    have hnat : Nat.ceil (max B₁ B₂) ≤ Nat.ceil (max B₁ B₂) + 1 := by omega
    exact le_trans (le_trans (le_max_right _ _) hceil) (by exact_mod_cast hnat)
  refine ⟨A, by dsimp [A]; omega, ?_⟩
  intro n Θ₁ Θ₂ hs
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hs₁ := hB₁ (Set.mem_image_of_mem _ hs)
  have hs₂ := hB₂ (Set.mem_image_of_mem _ hs)
  have hreal₁ : (Θ₁ : ℝ) ≤ (A : ℝ) * (n : ℝ) := by
    apply (div_le_iff₀ hn).mp
    exact le_trans hs₁ hBA₁
  have hreal₂ : (Θ₂ : ℝ) ≤ (A : ℝ) * (n : ℝ) := by
    apply (div_le_iff₀ hn).mp
    exact le_trans hs₂ hBA₂
  constructor
  · exact_mod_cast hreal₁
  · exact_mod_cast hreal₂

private theorem pairRemovalCylinderVolume_cutoff_le
    (A : ℕ) (n Θ₁ Θ₂ : ℕ+) (h₁ : (Θ₁ : ℕ) ≤ A * (n : ℕ))
    (h₂ : (Θ₂ : ℕ) ≤ A * (n : ℕ)) :
    pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) ≤
      (3 * (8 * A + 7)) * (n : ℕ) ^ 2 *
        (multipleSurfacesCutoff n + (n : ℕ)) := by
  have hfactor :
      2 * multipleSurfacesCutoff n + 4 * (Θ₁ : ℕ) + 4 * (Θ₂ : ℕ) + 5 ≤
        (8 * A + 7) * (multipleSurfacesCutoff n + (n : ℕ)) := by
    nlinarith [h₁, h₂, Nat.zero_le (multipleSurfacesCutoff n), Nat.zero_le A,
      Nat.zero_le (n : ℕ), n.pos]
  have hv := pairRemovalCylinderVolume_le_box n Θ₁ Θ₂ (multipleSurfacesCutoff n)
  have hvol : pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) ≤
      ((n : ℕ) ^ 2) *
        (2 * multipleSurfacesCutoff n + 4 * (Θ₁ : ℕ) +
          4 * (Θ₂ : ℕ) + 5) * 3 := by
    calc
      pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) ≤
          (n : ℕ) * (n : ℕ) *
            (2 * (multipleSurfacesCutoff n + 2 * (Θ₁ : ℕ) +
              2 * (Θ₂ : ℕ) + 2) + 1) * 3 := hv
      _ = ((n : ℕ) ^ 2) *
            (2 * multipleSurfacesCutoff n + 4 * (Θ₁ : ℕ) +
              4 * (Θ₂ : ℕ) + 5) * 3 := by ring
  calc
    pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) ≤
        ((n : ℕ) ^ 2) *
          (2 * multipleSurfacesCutoff n + 4 * (Θ₁ : ℕ) +
            4 * (Θ₂ : ℕ) + 5) * 3 := hvol
    _ ≤ ((n : ℕ) ^ 2) *
          ((8 * A + 7) * (multipleSurfacesCutoff n + (n : ℕ))) * 3 := by
          gcongr
    _ = (3 * (8 * A + 7)) * (n : ℕ) ^ 2 *
          (multipleSurfacesCutoff n + (n : ℕ)) := by ring

private theorem cutoff_volume_exponential_bound (n : ℕ+) :
    (multipleSurfacesCutoff n : ℝ) + (n : ℝ) ≤
      3 * Real.exp (((n : ℕ) : ℝ) ^ 2) := by
  let x : ℝ := ((n : ℕ) : ℝ) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hceil : (multipleSurfacesCutoff n : ℝ) < Real.exp x + 1 := by
    dsimp [multipleSurfacesCutoff, x]
    exact Nat.ceil_lt_add_one (Real.exp_nonneg _)
  have hnle : (n : ℝ) ≤ 1 + x := by
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
  have hnexp : (n : ℝ) ≤ Real.exp x := hnle.trans hexp
  have hexp1 : 1 ≤ Real.exp x := by
    have := Real.exp_pos x
    linarith [hexp]
  nlinarith [hceil.le, hnexp, hexp1]

private theorem pairRemoval_cutoff_probability_exponential
    (A : ℕ) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ), C ≤ β →
      pairRemovalKge3Probability n Θ₁ Θ₂ M β ≤
        C * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) ^ 2 *
          Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ)))
    (n Θ₁ Θ₂ : ℕ+) (β : ℝ)
    (h₁ : (Θ₁ : ℕ) ≤ A * (n : ℕ))
    (h₂ : (Θ₂ : ℕ) ≤ A * (n : ℕ)) (hβ : C + 4 ≤ β) :
    pairRemovalKge3Probability n Θ₁ Θ₂ (multipleSurfacesCutoff n) β ≤
      multipleSurfacesCutoffPrefactor A C *
        Real.exp (-(((n : ℕ) : ℝ) ^ 2)) := by
  let x : ℝ := ((n : ℕ) : ℝ) ^ 2
  let D : ℝ := (3 * (8 * A + 7) : ℕ)
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have harea : x ≤ (sectorArea n Θ₁ Θ₂ : ℝ) := by
    dsimp [x, sectorArea]
    push_cast
    nlinarith [Nat.zero_le ((n : ℕ) * (Θ₁ : ℕ)),
      Nat.zero_le ((n : ℕ) * (Θ₂ : ℕ))]
  have hbeta : 4 ≤ β - C := by linarith
  have hV : (pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) : ℝ) ≤
      D * (n : ℝ) ^ 2 *
        ((multipleSurfacesCutoff n : ℝ) + (n : ℝ)) := by
    have hnat := pairRemovalCylinderVolume_cutoff_le A n Θ₁ Θ₂ h₁ h₂
    dsimp [D]
    exact_mod_cast hnat
  have hcut := cutoff_volume_exponential_bound n
  have hnexp : (n : ℝ) ≤ Real.exp x := by
    have hx : 0 ≤ x := by positivity
    have hxexp := Real.add_one_le_exp x
    have hnle : (n : ℝ) ≤ 1 + x := by
      dsimp [x]
      nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
    linarith
  have hn4 : (n : ℝ) ^ 4 ≤ Real.exp (4 * x) := by
    have hpow := (pow_le_pow_left₀ hn0 hnexp 4)
    have hexpPow : Real.exp x ^ 4 = Real.exp (4 * x) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexpPow] at hpow
    exact hpow
  have hbase := hbound n Θ₁ Θ₂ (multipleSurfacesCutoff n) β (by linarith)
  have hareaβ : 8 * x ≤ 2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ) := by
    have hβ' : 0 ≤ β - C := by linarith
    have hAreal : 0 ≤ (sectorArea n Θ₁ Θ₂ : ℝ) := by positivity
    nlinarith [harea]
  have hV2 : (pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) : ℝ) ^ 2 ≤
      (D ^ 2) * 9 * Real.exp (6 * x) := by
    have hVnon : 0 ≤ (pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) : ℝ) := by positivity
    have hDnon : 0 ≤ D := by positivity
    have hcut' :
        D * (n : ℝ) ^ 2 * ((multipleSurfacesCutoff n : ℝ) + (n : ℝ)) ≤
          D * (n : ℝ) ^ 2 * (3 * Real.exp x) := by gcongr
    have hV' : (pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) : ℝ) ≤
        D * (n : ℝ) ^ 2 * (3 * Real.exp x) := le_trans hV hcut'
    have hsquare := (sq_le_sq₀ hVnon (by positivity)).2 hV'
    have hpow := hn4
    have hexpSquare : (Real.exp x) ^ 2 = Real.exp (2 * x) := by
      rw [← Real.exp_nat_mul]
      norm_num
    calc
      (pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) : ℝ) ^ 2 ≤
          (D * (n : ℝ) ^ 2 * (3 * Real.exp x)) ^ 2 := hsquare
      _ = D ^ 2 * 9 * (n : ℝ) ^ 4 * Real.exp (2 * x) := by
          calc
            (D * (n : ℝ) ^ 2 * (3 * Real.exp x)) ^ 2 =
                D ^ 2 * (n : ℝ) ^ 4 * (3 * Real.exp x) ^ 2 := by ring
            _ = D ^ 2 * 9 * (n : ℝ) ^ 4 * Real.exp (2 * x) := by
                rw [mul_pow, hexpSquare]
                ring
      _ ≤ D ^ 2 * 9 * Real.exp (6 * x) := by
          calc
            D ^ 2 * 9 * (n : ℝ) ^ 4 * Real.exp (2 * x) ≤
                D ^ 2 * 9 * Real.exp (4 * x) * Real.exp (2 * x) := by
                  gcongr
            _ = D ^ 2 * 9 * (Real.exp (4 * x) * Real.exp (2 * x)) := by ring
            _ = D ^ 2 * 9 * Real.exp (6 * x) := by
                  have hexp46 : Real.exp (4 * x) * Real.exp (2 * x) =
                      Real.exp (6 * x) := by
                    rw [← Real.exp_add]
                    congr 1
                    ring
                  rw [hexp46]
  have hExpo :
      Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ)) ≤ Real.exp (-8 * x) := by
    apply Real.exp_le_exp.mpr
    linarith [hareaβ]
  have hfinal := calc
      pairRemovalKge3Probability n Θ₁ Θ₂ (multipleSurfacesCutoff n) β ≤
          C * (pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) : ℝ) ^ 2 *
            Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ)) := hbase
      _ ≤ multipleSurfacesCutoffPrefactor A C * Real.exp (6 * x) *
            Real.exp (-8 * x) := by
              have hconst : 0 ≤ C := hC.le
              have hV2' := mul_le_mul hV2 hExpo (Real.exp_nonneg _) (by positivity)
              calc
                C * (pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) : ℝ) ^ 2 *
                    Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ)) =
                  C * ((pairRemovalCylinderVolume n Θ₁ Θ₂ (multipleSurfacesCutoff n) : ℝ) ^ 2 *
                    Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ))) := by ring
                _ ≤ C * (D ^ 2 * 9 * Real.exp (6 * x) * Real.exp (-8 * x)) :=
                    mul_le_mul_of_nonneg_left hV2' hconst
                _ = multipleSurfacesCutoffPrefactor A C * Real.exp (6 * x) *
                    Real.exp (-8 * x) := by
                    simp [multipleSurfacesCutoffPrefactor, D]
                    ring
      _ = multipleSurfacesCutoffPrefactor A C *
          (Real.exp (6 * x) * Real.exp (-8 * x)) := by ring
      _ = multipleSurfacesCutoffPrefactor A C * Real.exp (-2 * x) := by
            have hexp68 : Real.exp (6 * x) * Real.exp (-8 * x) =
                Real.exp (-2 * x) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [hexp68]
  have hx : 0 ≤ x := by positivity
  calc
    pairRemovalKge3Probability n Θ₁ Θ₂ (multipleSurfacesCutoff n) β ≤
        multipleSurfacesCutoffPrefactor A C * Real.exp (-2 * x) := hfinal
    _ ≤ multipleSurfacesCutoffPrefactor A C * Real.exp (-x) := by
        have hcoeff : 0 ≤ multipleSurfacesCutoffPrefactor A C := by
          unfold multipleSurfacesCutoffPrefactor
          positivity
        apply mul_le_mul_of_nonneg_left _ hcoeff
        apply Real.exp_le_exp.mpr
        linarith
    _ = multipleSurfacesCutoffPrefactor A C * Real.exp (-(((n : ℕ) : ℝ) ^ 2)) := by
        simp [x]

private theorem endSeparatingCount_ne_one_iff_ge_three
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ ≠ 1 ↔
      3 ≤ TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ := by
  have hodd := TiltedIsing.Impl.Erasure.endSeparatingCount_odd n Θ₁ Θ₂ M σ
  constructor
  · intro hne
    rcases hodd with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst k
      have heq : TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1 := by
        simpa using hk
      exact (hne heq).elim
    · omega
  · intro hge heq
    omega

/-- For the finite cylinder, conditioning on `K=1` changes the Gibbs law by exactly the
probability of `K≥3` (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). The total-variation convention is
one half of the sum of absolute atom-mass differences. -/
theorem multipleSurfacesTV_eq_kge3Probability
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (hK : 0 < multipleSurfacesKOneWeight n Θ₁ Θ₂ M β) :
    multipleSurfacesTV n Θ₁ Θ₂ M β hK =
      pairRemovalKge3Probability n Θ₁ Θ₂ M β := by
  classical
  let Config := PairRemovalConfig n Θ₁ Θ₂ M
  letI : Fintype Config := (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  let w : Config → ℝ := fun σ =>
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))
  let P : Config → Prop := fun σ =>
    TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1
  let A : Finset Config := Finset.univ.filter P
  let B : Finset Config := Finset.univ.filter (fun σ => ¬ P σ)
  let S : ℝ := ∑ σ ∈ A, w σ
  let Z : ℝ := ∑ σ : Config, w σ
  let f : Config → ℝ := fun σ =>
    |multipleSurfacesGibbsMass n Θ₁ Θ₂ M β σ -
      multipleSurfacesConditionalMass n Θ₁ Θ₂ M β hK σ|
  have hSdef : S = multipleSurfacesKOneWeight n Θ₁ Θ₂ M β := by
    rfl
  have hZdef : Z = pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
    rfl
  have hSpos : 0 < S := by simpa [hSdef] using hK
  have hSleZ : S ≤ Z := by
    dsimp [S, Z, A]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro σ hσ _
    exact (Real.exp_pos _).le
  have hZpos : 0 < Z := lt_of_lt_of_le hSpos hSleZ
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset Config) P w
  have hdecomp : S + (∑ σ ∈ B, w σ) = Z := by
    simpa [S, Z, A, B] using hsplit
  have hBdecomp : (∑ σ ∈ B, w σ) = Z - S := by linarith
  have hcoef : 0 ≤ (Z - S) / (S * Z) :=
    div_nonneg (sub_nonneg.mpr hSleZ) (by positivity)
  have hcond (σ : Config) :
      multipleSurfacesConditionalMass n Θ₁ Θ₂ M β hK σ =
        if P σ then w σ / S else 0 := by
    unfold multipleSurfacesConditionalMass
    rw [← hSdef]
  have hfull (σ : Config) :
      multipleSurfacesGibbsMass n Θ₁ Θ₂ M β σ = w σ / Z := by
    unfold multipleSurfacesGibbsMass
    rw [← hZdef]
  have hpoint (σ : Config) : f σ =
      if P σ then w σ * ((Z - S) / (S * Z)) else w σ / Z := by
    dsimp [f]
    rw [hfull, hcond]
    by_cases hp : P σ
    · have hdiff : w σ / Z - w σ / S =
          -(w σ * ((Z - S) / (S * Z))) := by
        field_simp [hZpos.ne', hSpos.ne']
        ring
      simp only [if_pos hp]
      rw [hdiff, abs_neg, abs_of_nonneg]
      exact mul_nonneg (Real.exp_pos _).le hcoef
    · have hw : 0 ≤ w σ := (Real.exp_pos _).le
      simp only [if_neg hp]
      rw [sub_zero, abs_of_nonneg (div_nonneg hw hZpos.le)]
  have hIn : (∑ σ ∈ A, f σ) = (Z - S) / Z := by
    calc
      (∑ σ ∈ A, f σ) = ∑ σ ∈ A, w σ * ((Z - S) / (S * Z)) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        have hp : P σ := (Finset.mem_filter.mp hσ).2
        rw [hpoint σ, if_pos hp]
      _ = S * ((Z - S) / (S * Z)) := by
        simpa [S] using (Finset.sum_mul A w ((Z - S) / (S * Z))).symm
      _ = (Z - S) / Z := by
        field_simp [hSpos.ne', hZpos.ne']
  have hOut : (∑ σ ∈ B, f σ) = (Z - S) / Z := by
    calc
      (∑ σ ∈ B, f σ) = ∑ σ ∈ B, w σ / Z := by
        apply Finset.sum_congr rfl
        intro σ hσ
        have hp : ¬ P σ := (Finset.mem_filter.mp hσ).2
        rw [hpoint σ, if_neg hp]
      _ = (∑ σ ∈ B, w σ) / Z := by rw [Finset.sum_div]
      _ = (Z - S) / Z := by rw [hBdecomp]
  have hL1 : (∑ σ : Config, f σ) = 2 * ((Z - S) / Z) := by
    calc
      (∑ σ : Config, f σ) = (∑ σ ∈ A, f σ) + (∑ σ ∈ B, f σ) := by
        simpa [A, B] using (Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset Config) P f).symm
      _ = 2 * ((Z - S) / Z) := by rw [hIn, hOut]; ring
  have hTV : multipleSurfacesTV n Θ₁ Θ₂ M β hK = (Z - S) / Z := by
    unfold multipleSurfacesTV
    change (1 / 2 : ℝ) * (∑ σ : Config, f σ) = (Z - S) / Z
    rw [hL1]
    ring
  have hfilter : B = Finset.univ.filter
      (fun σ : Config => 3 ≤ TiltedIsing.Impl.Erasure.endSeparatingCount
        n Θ₁ Θ₂ M σ) := by
    ext σ
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [P] using endSeparatingCount_ne_one_iff_ge_three n Θ₁ Θ₂ M σ
  have hBweight : (∑ σ ∈ B, w σ) = pairRemovalKge3Weight n Θ₁ Θ₂ M β := by
    unfold pairRemovalKge3Weight
    rw [hfilter]
  rw [hTV, pairRemovalKge3Probability, ← hZdef, ← hBdecomp, hBweight]

private theorem multipleSurfaces_positiveIndex_coe_tendsto :
    Tendsto (fun k : ℕ+ => (k : ℝ)) atTop atTop := by
  have hcoe : Tendsto (fun k : ℕ+ => (k : ℕ)) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun n => ?_
    refine Filter.eventually_atTop.2 ?_
    refine ⟨⟨n + 1, Nat.succ_pos n⟩, ?_⟩
    intro k hk
    have hkN : n + 1 ≤ (k : ℕ) :=
      (PNat.coe_le_coe ⟨n + 1, Nat.succ_pos n⟩ k).2 hk
    exact le_trans (Nat.le_succ n) hkN
  exact tendsto_natCast_atTop_atTop.comp hcoe

/-- Source node `prop:ising-multiple-surfaces#cutoff-tv`
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). For every sequence of positive windings whose slopes
remain in the fixed compact positive set, the cutoff event probability has an exponential
`n²` bound, its total-variation distance from the law conditioned on `K=1` equals that
probability at every index, and both errors tend to zero. -/
theorem isingMultipleSurfaces_cutoffTV (S : Set (ℝ × ℝ))
    (hS : IsCompactPositiveSlopeSet S) :
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ (Θ₁ Θ₂ : ℕ+ → ℕ+) (β : ℝ), β₀ ≤ β →
        (∀ n : ℕ+, multipleSurfacesSlope n (Θ₁ n) (Θ₂ n) ∈ S) →
        (∀ n : ℕ+,
          pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β ≤
            C * Real.exp (-c * ((n : ℕ) : ℝ) ^ 2)) ∧
        (∀ n : ℕ+,
          multipleSurfacesTV n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β
              (multipleSurfacesKOneWeight_pos n (Θ₁ n) (Θ₂ n)
                (multipleSurfacesCutoff n) β) =
            pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n)
              (multipleSurfacesCutoff n) β) ∧
        Tendsto (fun n : ℕ+ => pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n)
          (multipleSurfacesCutoff n) β) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ+ => multipleSurfacesTV n (Θ₁ n) (Θ₂ n)
          (multipleSurfacesCutoff n) β
          (multipleSurfacesKOneWeight_pos n (Θ₁ n) (Θ₂ n)
            (multipleSurfacesCutoff n) β)) atTop (𝓝 0) := by
  obtain ⟨A, hApos, hA⟩ := compactSlope_component_bound S hS
  rcases pairRemoval_probability_bound with ⟨C₀, hC₀, hpair⟩
  let Ccut : ℝ := multipleSurfacesCutoffPrefactor A C₀
  let β₀ : ℝ := C₀ + 4
  have hCcut : 0 < Ccut := by
    dsimp [Ccut, multipleSurfacesCutoffPrefactor]
    positivity
  refine ⟨1, Ccut, β₀, by norm_num, hCcut, ?_, ?_⟩
  · dsimp [β₀]
    linarith
  · intro Θ₁ Θ₂ β hβ hslopes
    have hbound (n : ℕ+) :
        pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β ≤
          Ccut * Real.exp (-1 * ((n : ℕ) : ℝ) ^ 2) := by
      obtain ⟨h₁, h₂⟩ := hA n (Θ₁ n) (Θ₂ n) (hslopes n)
      have hcut := pairRemoval_cutoff_probability_exponential
        A C₀ hC₀ hpair n (Θ₁ n) (Θ₂ n) β h₁ h₂ (by dsimp [β₀] at hβ ⊢; linarith)
      simpa [Ccut] using hcut
    have hcoetendsto := multipleSurfaces_positiveIndex_coe_tendsto
    have hsquare : Tendsto (fun n : ℕ+ => ((n : ℝ) ^ 2)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro x
      have hlarge := (Filter.tendsto_atTop.1 hcoetendsto) (max x 1)
      filter_upwards [hlarge] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right x 1) hn
      have hxn : x ≤ (n : ℝ) := le_trans (le_max_left x 1) hn
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hexp : Tendsto (fun n : ℕ+ => Ccut * Real.exp (-((n : ℝ) ^ 2)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsquare).const_mul Ccut
    have hexp' : Tendsto (fun n : ℕ+ => Ccut * Real.exp (-1 * ((n : ℝ) ^ 2)))
        atTop (𝓝 0) := by
      convert hexp using 1 <;> congr 1 <;> ring
    have hprobpos (n : ℕ+) :
        0 ≤ pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β := by
      unfold pairRemovalKge3Probability
      apply div_nonneg
      · unfold pairRemovalKge3Weight
        apply Finset.sum_nonneg
        intro σ hσ
        exact (Real.exp_pos _).le
      · have hZ : 0 < pairRemovalPartitionFunction n (Θ₁ n) (Θ₂ n)
            (multipleSurfacesCutoff n) β := by
          letI : Fintype (PairRemovalConfig n (Θ₁ n) (Θ₂ n)
              (multipleSurfacesCutoff n)) :=
            (TiltedIsing.tiltedConfigs_finite n (Θ₁ n) (Θ₂ n)
              (multipleSurfacesCutoff n)).fintype
          obtain ⟨σ, hσ, _⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty
            n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n)
          let s : PairRemovalConfig n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) :=
            ⟨σ, hσ⟩
          unfold pairRemovalPartitionFunction
          apply Finset.sum_pos
          · intro τ hτ
            exact Real.exp_pos _
          · exact ⟨s, Finset.mem_univ _⟩
        exact hZ.le
    have hprobzero : Tendsto
        (fun n : ℕ+ => pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n)
          (multipleSurfacesCutoff n) β) atTop (𝓝 0) := by
      apply squeeze_zero'
        (Filter.Eventually.of_forall hprobpos)
        (Filter.Eventually.of_forall hbound)
        hexp'
    have hTVeq (n : ℕ+) :
        multipleSurfacesTV n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β
            (multipleSurfacesKOneWeight_pos n (Θ₁ n) (Θ₂ n)
              (multipleSurfacesCutoff n) β) =
          pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β :=
      multipleSurfacesTV_eq_kge3Probability n (Θ₁ n) (Θ₂ n)
        (multipleSurfacesCutoff n) β
        (multipleSurfacesKOneWeight_pos n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β)
    have hTVzero : Tendsto
        (fun n : ℕ+ => multipleSurfacesTV n (Θ₁ n) (Θ₂ n)
          (multipleSurfacesCutoff n) β
          (multipleSurfacesKOneWeight_pos n (Θ₁ n) (Θ₂ n)
            (multipleSurfacesCutoff n) β)) atTop (𝓝 0) := by
      exact hprobzero.congr' (Filter.Eventually.of_forall fun n => (hTVeq n).symm)
    exact ⟨hbound, hTVeq, hprobzero, hTVzero⟩

/-- The finite-cylinder pair-removal estimate together with the joint-cutoff probability and
total-variation conclusions of `prop:ising-multiple-surfaces`
(Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem isingMultipleSurfaces :
    (∃ C : ℝ, 0 < C ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ), C ≤ β →
        pairRemovalKge3Probability n Θ₁ Θ₂ M β ≤
          C * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) ^ 2 *
            Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ))) ∧
    (∀ S : Set (ℝ × ℝ), IsCompactPositiveSlopeSet S →
      ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
        ∀ (Θ₁ Θ₂ : ℕ+ → ℕ+) (β : ℝ), β₀ ≤ β →
          (∀ n : ℕ+, multipleSurfacesSlope n (Θ₁ n) (Θ₂ n) ∈ S) →
          (∀ n : ℕ+,
            pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β ≤
              C * Real.exp (-c * ((n : ℕ) : ℝ) ^ 2)) ∧
          (∀ n : ℕ+,
            multipleSurfacesTV n (Θ₁ n) (Θ₂ n) (multipleSurfacesCutoff n) β
                (multipleSurfacesKOneWeight_pos n (Θ₁ n) (Θ₂ n)
                  (multipleSurfacesCutoff n) β) =
              pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n)
                (multipleSurfacesCutoff n) β) ∧
          Tendsto (fun n : ℕ+ => pairRemovalKge3Probability n (Θ₁ n) (Θ₂ n)
            (multipleSurfacesCutoff n) β) atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ+ => multipleSurfacesTV n (Θ₁ n) (Θ₂ n)
            (multipleSurfacesCutoff n) β
            (multipleSurfacesKOneWeight_pos n (Θ₁ n) (Θ₂ n)
              (multipleSurfacesCutoff n) β)) atTop (𝓝 0)) := by
  refine ⟨pairRemoval_probability_bound, ?_⟩
  intro S hS
  exact isingMultipleSurfaces_cutoffTV S hS

end TiltedIsing.Impl.Ising

end
