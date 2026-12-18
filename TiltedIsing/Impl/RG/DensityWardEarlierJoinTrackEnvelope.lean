-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinGroupedTrackPrice
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinMovingTrack
import all TiltedIsing.Impl.RG.DensityWardEarlierJoinMovingTrack

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

set_option backward.isDefEq.respectTransparency false in
/-- A common birth price propagates on the plane track's occurrence
labels. Retained subsets contribute inside finite fibres at every lag,
and the sum of the fibre prices contracts at each shell. -/
theorem selectedEarlierJoinMovingTrack_groupedEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (start : ℕ) (κ ρ : ℝ),
    0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
    let D := packet7C3SelectedChart P i
    let Side := Ioi (0 : ℝ)
    let l : Filter Side := comap Subtype.val atTop
    let T (L : Side) := packet7InitialRadius D / 2 * L.val
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let hR (j : ℕ) : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two j)
    let mass {m : ℕ} (j : ℕ) (L : Side) (w : NativeEarlierJoinWord m) :=
      let : Fact (0 < R j*T L) := ⟨mul_pos (hR j) (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      nativeJetMass (T L) κ ρ (R j) (R j) w.dirs w.measure
    ∀ {H J : Type} {K : J → Type} [∀ a, Finite (K a)] (e : (Σ a, K a) ≃ H)
      (birth : H → NativeEarlierJoinWord 2)
      {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
      (A : Side → ∀ a, VM (birth a).degree 2) (O : Side → ∀ j k, VM (ordinary j k).degree 0)
      (B : J → ℝ≥0∞) (E : ∀ j, I j → ℝ≥0∞),
    (∑' a, B a) < ⊤ →
    (∀ j, start ≤ j → ‖nativeStepRatio D g j‖ ≤ 1/201 ∧
      ENNReal.ofReal θ * (∑' a, E j a) ≤ ENNReal.ofReal (1/4096 : ℝ)) →
    (∀ j, start ≤ j → ∀ᶠ L in l, ∀ k, mass j L {ordinary j k with measure := O L j k} ≤ E j k) →
    (∀ᶠ L in l, ∀ a, (∑' k : K a, mass start L {birth (e ⟨a,k⟩) with measure := A L (e ⟨a,k⟩)}) ≤ B a) →
    let V := nativeEarlierJoinPlaneTrack birth D g start ordinary
    let U (L : Side) :=
      let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      nativeEarlierJoinMovingTrack birth D g L.val start ordinary (A L) (O L)
    ∀ n, ∃ (J' : Type) (K' : J' → Type) (_ : ∀ a, Finite (K' a))
      (e' : (Σ a, K' a) ≃ (V n).1) (B' : J' → ℝ≥0∞),
      (∑' a, B' a) ≤ ENNReal.ofReal (9/16 : ℝ)^n * (∑' a, B a) ∧
      ∀ᶠ L in l, ∀ a, (∑' k : K' a,
        mass (start+n) L {(V n).2 (e' ⟨a,k⟩) with measure := U L n (e' ⟨a,k⟩)}) ≤ B' a := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedEarlierJoinChildBlock_mass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g start κ ρ hκ hCap hρ D Side l T R hR mass H J K hK e birth I ordinary A O B E
    hB hGuard hOrd hBirth V U n
  let q := ENNReal.ofReal (9/16 : ℝ)
  induction n with
  | zero =>
    refine ⟨J, K, hK, e, B, by simp only [pow_zero, one_mul, le_refl],
      ?_⟩
    simp only [Nat.add_zero]
    exact hBirth
  | succ n ih =>
    obtain ⟨J₀, K₀, hK₀, e₀, B₀, hB₀, hRows⟩ := ih
    let j := start+n
    let ordinary' := ordinary j
    let C := earlierJoinChildBlockCost (ENNReal.ofReal θ) (E j)
    let F (a : J₀) (k : K₀ a) (p : Unit ⊕ (Σ m, Fin (m+1) → I j)) :=
      earlierJoinChildBlock ordinary' ((V n).2 (e₀ ⟨a,k⟩)) p
    let e' := earlierJoinGroupedChildrenEquiv e₀ ordinary' (V n).2
    let parent (L : Side) (a : J₀) (k : K₀ a) :=
      mass j L {(V n).2 (e₀ ⟨a,k⟩) with measure := U L n (e₀ ⟨a,k⟩)}
    let child (L : Side) (a : J₀) (k : K₀ a) (p : Unit ⊕ (Σ m, Fin (m+1) → I j)) (z : F a k p) :=
      let x := e' ⟨(a,p),k,z⟩
      mass (start+(n+1)) L {(V (n+1)).2 x with measure := U L (n+1) x}
    obtain ⟨hz, hSmall⟩ := hGuard j (Nat.le_add_right ..)
    have hB₀finite : (∑' a, B₀ a) < ⊤ :=
      hB₀.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hB)
    have hSide : ∀ᶠ L : Side in l, 1 ≤ R j * L.val :=
      (tendsto_comap : Tendsto (Subtype.val : Side → ℝ) l atTop).eventually
        ((tendsto_id.const_mul_atTop (hR j)).eventually_ge_atTop 1)
    have hRadius : R (start+(n+1)) = R j/2 := by
      dsimp only [R, j]
      rw [← Nat.add_assoc, pow_succ, mul_inv_rev, div_eq_mul_inv, mul_comm]
    have hChild : ∀ᶠ L in l, ∀ a k p, (∑' z, child L a k p z) ≤ C p * parent L a k := by
      filter_upwards [hRows, hOrd j (Nat.le_add_right ..), hSide] with L hL hOL hLarge a k p
      let x := e₀ ⟨a,k⟩
      let root := (V n).2 x
      let moving := {root with measure := U L n x}
      let movingOrd (k : I j) := {ordinary' k with measure := O L j k}
      let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let : Fact (0 < (R j/2)*T L) := ⟨mul_pos (half_pos (hR j)) Fact.out⟩
      have hRoot : parent L a k < ⊤ :=
        ((ENNReal.le_tsum (f := parent L a) k).trans (hL a)).trans_lt
          ((ENNReal.le_tsum a).trans_lt hB₀finite)
      have h := hStep i g j L.val L.property hz hLarge κ ρ hκ hCap hρ moving movingOrd
        (E j) hSmall hRoot hOL p
      refine (le_of_eq (tsum_congr ?_)).trans h
      intro z
      let p' := earlierJoinChildBlockEquiv ordinary' root ⟨p,z⟩
      have hWord := earlierJoinChild_eq_plane_with_measure D g L.val j ordinary' root
        p' (U L n x) (O L j)
      change mass (start+(n+1)) L
        {earlierJoinPlaneChild D g j ordinary' root p' with measure := U L (n+1) ⟨x,p'⟩} = _
      have hEq :
          {earlierJoinPlaneChild D g j ordinary' root p' with measure := U L (n+1) ⟨x,p'⟩} =
            earlierJoinChild D g L.val j movingOrd moving p' := by
        exact hWord.symm
      rw [hEq]
      simp only [mass, hRadius]
      rcases p with ⟨⟩ | ⟨m,y⟩ <;> rfl
    obtain ⟨hTotal, hNext⟩ := earlierJoinGroupedPrice_step l parent child B₀ C q
      (earlierJoinChildBlockCost_tsum_le _ _ hSmall) hRows hChild
    refine ⟨_, _, fun a => ?_, e', fun a => C a.2 * B₀ a.1, ?_, hNext⟩
    · let := hK₀ a.1
      change Finite (Σ k : K₀ a.1, F a.1 k a.2)
      infer_instance
    · exact hTotal.trans ((mul_le_mul' le_rfl hB₀).trans_eq (by rw [pow_succ', mul_assoc]))

/-- A fibre envelope on the common plane labels gives the native family
mass required by the per-label plane convergence and masked track read. -/
theorem nativeEarlierJoinTrack_familyMass_le_of_groupedEnvelope
    (D : AdaptedInfraredCutoffData) (g : ℂ) (κ ρ : ℝ) (start n : ℕ)
    {H J : Type} {K : J → Type} (birth : H → NativeEarlierJoinWord 2)
    {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0) :
    let Side := Ioi (0 : ℝ)
    let l : Filter Side := comap Subtype.val atTop
    let T (L : Side) := packet7InitialRadius D / 2 * L.val
    let R := ((2 : ℝ)^(start+n))⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let V := nativeEarlierJoinPlaneTrack birth D g start ordinary n
    ∀ (A : Side → ∀ a, VM (birth a).degree 2) (O : Side → ∀ j k, VM (ordinary j k).degree 0)
      (e : (Σ a, K a) ≃ V.1) (B : J → ℝ≥0∞),
    let U (L : Side) :=
      let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      nativeEarlierJoinMovingTrack birth D g L.val start ordinary (A L) (O L) n
    let mass (L : Side) (a : V.1) :=
      let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      nativeJetMass (T L) κ ρ R R (V.2 a).dirs (U L a)
    (∀ᶠ L in l, ∀ a, (∑' k : K a, mass L (e ⟨a,k⟩)) ≤ B a) →
    ∀ᶠ L in l,
      let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let track := nativeEarlierJoinTrack (fun a => {birth a with measure := A L a}) D g L.val start
        (fun j k => {ordinary j k with measure := O L j k}) n
      nativeEarlierJoinFamilyMass track.2 (T L) κ ρ R ≤ ∑' a, B a := by
  intro Side l T R hR V A O e B U mass hPrice
  filter_upwards [hPrice] with L hL
  intro hT track
  let : Fact (0 < T L) := hT
  let : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
  obtain ⟨eqv, hWords⟩ := nativeEarlierJoinMovingTrack_eq_torus birth D g L.val start ordinary (A L) (O L) n
  rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T L)]
  change (∑' a : track.1, nativeJetMass (T L) κ ρ R R (track.2 a).dirs (track.2 a).measure) ≤ _
  calc
    _ = ∑' a : track.1, mass L (eqv a) := by
      apply tsum_congr
      intro a
      have ha : track.2 a = {(V.2 (eqv a)) with measure := U L (eqv a)} := hWords a
      rw [ha]
    _ ≤ _ := by
      rw [eqv.tsum_eq, ← e.tsum_eq, ENNReal.tsum_sigma']
      exact ENNReal.tsum_le_tsum hL

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
