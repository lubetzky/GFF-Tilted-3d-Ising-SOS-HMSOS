-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AntiperiodizationCalibration
public import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import all TiltedIsing.Impl.Reference.C3QuarticSlowProbeMass
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Exterior coordinates of the calibrated antiperiodization

The coordinate of `packet7C3CalibratedAntiperiodization` at a retained exterior word is, up to
the colour signs and the inverse area power, the sampled symbol at the corresponding
flavour and mode data.  This is the sampled counterpart of `planeRow_coord_eq_fourierSum`. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The native chirality of the generator of the oriented flavour recovers the chirality. -/
theorem seedJetLabel_chirality (G : AdaptedInfraredCutoffData) (w : ℤˣ) (p : Bool) :
    packet7C3NativeModeChirality G (packet7C3SeedJetLabel G w p) = w := by
  unfold packet7C3NativeModeChirality packet7C3SeedJetLabel
  have hflav : ∀ (v : Fin 2) (b : Bool),
      infraredLabelFlavor (if b then jetBlackLabel v else jetWhiteLabel v) = v := by
    intro v b
    cases b <;> (apply Fin.ext; simp [infraredLabelFlavor, jetBlackLabel, jetWhiteLabel]; try omega)
  simp only [hflav, referenceLatticeOrientedFlavor_involutive]
  rcases Int.units_eq_one_or w with rfl | rfl <;> simp

/-- The native colour of the generator of the oriented flavour recovers the colour. -/
theorem seedJetLabel_colour (G : AdaptedInfraredCutoffData) (w : ℤˣ) (p : Bool) :
    packet7C3NativeModeColour (packet7C3SeedJetLabel G w p) = p := by
  unfold packet7C3NativeModeColour packet7C3SeedJetLabel
  cases p <;> simp [jetBlackLabel, jetWhiteLabel]

/-- The signed mode generator evaluated at a `φ` index. -/
theorem nativeModeGenerator_apply_phi (G : AdaptedInfraredCutoffData) (L : ℝ)
    (x : Packet7C3NativeMode G L) (i' : Fin (irDim (packet7InitialRadius G) L)) (p' : Bool) :
    packet7C3NativeModeGenerator G L x (phiIdx i' p') =
      if (irEquiv (packet7InitialRadius G) L (x.2, packet7C3NativeModeChirality G x.1) = i' ∧
          packet7C3NativeModeColour x.1 = p') then (if p' then 1 else -1) else 0 := by
  classical
  unfold packet7C3NativeModeGenerator
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, phiIdx_inj]
  by_cases h : irEquiv (packet7InitialRadius G) L (x.2, packet7C3NativeModeChirality G x.1) = i' ∧
      packet7C3NativeModeColour x.1 = p'
  · have h' : i' = irEquiv (packet7InitialRadius G) L (x.2, packet7C3NativeModeChirality G x.1) ∧
        p' = packet7C3NativeModeColour x.1 := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h, mul_one, h.2]
  · have h' : ¬(i' = irEquiv (packet7InitialRadius G) L (x.2, packet7C3NativeModeChirality G x.1) ∧
        p' = packet7C3NativeModeColour x.1) := fun hh => h ⟨hh.1.symm, hh.2.symm⟩
    simp only [h, h', ite_false, mul_zero]

/-- The generator of the flavour and mode attached to a retained slot is the only one whose
coordinate at that slot is nonzero. -/
theorem nativeModeGenerator_apply_phi_eq (G : AdaptedInfraredCutoffData) (L : ℝ)
    (x : Packet7C3NativeMode G L) (i' : Fin (irDim (packet7InitialRadius G) L)) (p' : Bool) :
    packet7C3NativeModeGenerator G L x (phiIdx i' p') =
      if x = (packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm i').2 p',
          ((irEquiv (packet7InitialRadius G) L).symm i').1) then (if p' then 1 else -1) else 0 := by
  classical
  rw [nativeModeGenerator_apply_phi]
  have key : (irEquiv (packet7InitialRadius G) L (x.2, packet7C3NativeModeChirality G x.1) = i' ∧
      packet7C3NativeModeColour x.1 = p') ↔
      x = (packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm i').2 p',
          ((irEquiv (packet7InitialRadius G) L).symm i').1) := by
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (x.2, packet7C3NativeModeChirality G x.1) =
          (irEquiv (packet7InitialRadius G) L).symm i' := by
        rw [← h1, Equiv.symm_apply_apply]
      have hx2 : x.2 = ((irEquiv (packet7InitialRadius G) L).symm i').1 := congrArg Prod.fst h3
      have hx1 : packet7C3NativeModeChirality G x.1 =
          ((irEquiv (packet7InitialRadius G) L).symm i').2 := congrArg Prod.snd h3
      refine Prod.ext ?_ hx2
      rw [← hx1, ← h2]
      exact (packet7C3SeedJetLabel_nativeMode G x.1).symm
    · intro h
      subst h
      refine ⟨?_, seedJetLabel_colour G _ _⟩
      simp only [seedJetLabel_chirality]
      exact (irEquiv (packet7InitialRadius G) L).apply_symm_apply i'
  simp only [key]

private theorem retainedCoordinate_eq_det' {d l : ℕ} (hl : 2*d = l) (u : Finset (Fin l)) {k : ℕ}
    (hk : u.card = k) (v : Fin k → Fin l → ℂ) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin l))).coord u
      (ExteriorAlgebra.ιMulti ℂ k v) =
        (Matrix.of fun i j => v i (u.orderEmbOfFin hk j)).det := by
  subst hl
  subst hk
  exact occupiedExterior_coord_eq_det u v

private theorem retainedCoordinate_eq_zero_of_card_ne {d l : ℕ} (hl : 2*d = l)
    (u : Finset (Fin l)) {k : ℕ} (v : Fin k → Fin l → ℂ) (hk : u.card ≠ k) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin l))).coord u
      (ExteriorAlgebra.ιMulti ℂ k v) = 0 := by
  subst l
  exact coord_ιMulti_eq_zero_of_card_ne v hk

/-- The coordinate of a word of mode generators at a retained exterior support. -/
private theorem modeWord_coord (G : AdaptedInfraredCutoffData) (L : ℝ) {N : ℕ}
    (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hf : u.card = N)
    (i : Fin N → Fin (irDim (packet7InitialRadius G) L)) (p : Fin N → Bool)
    (hu : ∀ k, u.orderEmbOfFin hf k = phiIdx (i k) (p k))
    (a : Fin N → Packet7C3NativeMode G L) :
    let c := packet7InitialRadius G
    let m k := (irEquiv c L).symm (i k)
    let ā : Fin N → Packet7C3NativeMode G L :=
      fun k => (packet7C3SeedJetLabel G (m k).2 (p k), (m k).1)
    (basis (irDim c L)).coord u (ExteriorAlgebra.ιMulti ℂ N
        (packet7C3NativeModeGenerator G L ∘ a)) =
      ∑ π : Equiv.Perm (Fin N), (π.sign : ℂ) *
        (if a = ā ∘ π then ∏ k, (if p k then (1 : ℂ) else -1) else 0) := by
  classical
  intro c m ā
  have hlen : 2 * (2 * irDim c L) = 4 * irDim c L := by omega
  rw [show TwoBlock.basis (irDim c L) =
    Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L))) from rfl,
    retainedCoordinate_eq_det' hlen u hf, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, hu, Function.comp_apply,
    nativeModeGenerator_apply_phi_eq]
  change (π.sign : ℂ) * ∏ r, (if a r = ā (π r) then (if p (π r) then (1 : ℂ) else -1) else 0) = _
  rw [Finset.prod_ite_zero]
  by_cases h : a = ā ∘ π
  · have h' : ∀ r ∈ Finset.univ, a r = ā (π r) := fun r _ => congrFun h r
    rw [if_pos h', if_pos h, Equiv.prod_comp π (fun k => if p k then (1 : ℂ) else -1)]
  · have h' : ¬ ∀ r ∈ Finset.univ, a r = ā (π r) :=
      fun hh => h (funext fun r => hh r (Finset.mem_univ r))
    rw [if_neg h', if_neg h]

open Classical in
/-- The coordinate of the calibrated antiperiodization at a retained exterior support is the
sampled symbol at the corresponding flavour and mode data, times the colour signs and the
inverse area power.  The permutation sum of the exterior word cancels against the factorial
of the weight because the sampled symbol has the full exterior permutation sign. -/
theorem packet7C3CalibratedAntiperiodization_coord
    (G : AdaptedInfraredCutoffData) (L : ℝ) (K : JetKernel G.shell.p) {f : ℕ}
    (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hf : u.card = f + 2)
    (i : Fin (f + 2) → Fin (irDim (packet7InitialRadius G) L)) (p : Fin (f + 2) → Bool)
    (hu : ∀ k, u.orderEmbOfFin hf k = phiIdx (i k) (p k)) :
    let c := packet7InitialRadius G
    let m k := (irEquiv c L).symm (i k)
    let α k := packet7C3SeedJetLabel G (m k).2 (p k)
    let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
    (basis (irDim c L)).coord u (packet7C3CalibratedAntiperiodization G L K) =
      (∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ) ^ 2) ^ (f + 1))⁻¹ *
        (if InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta G.shell.p α q k)
          then K.symbol (f + 1) α q else 0) := by
  classical
  intro c m α q
  have hlen : 2 * (2 * irDim c L) = 4 * irDim c L := by omega
  let ā : Fin (f + 2) → Packet7C3NativeMode G L := fun k => (α k, (m k).1)
  have hfmem : f ∈ Finset.range (2 * (2 * irDim c L)) := by
    have hcard : u.card ≤ 4 * irDim c L := by simpa using Finset.card_le_univ u
    rw [Finset.mem_range]; omega
  let S : ℂ := ∏ k, if p k then (1 : ℂ) else -1
  let W : ℂ := (((L : ℂ) ^ 2) ^ (f + 1) * ((f + 2).factorial : ℂ))⁻¹
  let cond (a : Fin (f + 2) → Packet7C3NativeMode G L) : Prop :=
    InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta G.shell.p (Prod.fst ∘ a)
      (packet7C3NativeModeMomentum G L ∘ a) i)
  let sym (a : Fin (f + 2) → Packet7C3NativeMode G L) : ℂ :=
    K.symbol (f + 1) (Prod.fst ∘ a) (packet7C3NativeModeMomentum G L ∘ a)
  have hterm : ∀ a : Fin (f + 2) → Packet7C3NativeMode G L,
      (basis (irDim c L)).coord u (if cond a then (W * sym a) •
        ExteriorAlgebra.ιMulti ℂ (f + 2) (packet7C3NativeModeGenerator G L ∘ a) else 0) =
      ∑ π : Equiv.Perm (Fin (f + 2)), if cond a then
        W * sym a * ((π.sign : ℂ) * (if a = ā ∘ π then S else 0)) else 0 := by
    intro a
    by_cases hc : cond a
    · rw [if_pos hc, map_smul, smul_eq_mul, modeWord_coord G L u hf i p hu a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => by rw [if_pos hc]
    · rw [if_neg hc, map_zero]
      exact (Finset.sum_eq_zero fun π _ => by rw [if_neg hc]).symm
  unfold packet7C3CalibratedAntiperiodization packet7C3ModeSymbolPolynomial
  rw [map_sum, Finset.sum_eq_single_of_mem f hfmem]
  · rw [map_sum]
    change (∑ a : Fin (f + 2) → Packet7C3NativeMode G L, (basis (irDim c L)).coord u
      (if cond a then (W * sym a) • ExteriorAlgebra.ιMulti ℂ (f + 2)
        (packet7C3NativeModeGenerator G L ∘ a) else 0)) = _
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hπ (π : Equiv.Perm (Fin (f + 2))) :
        (∑ a : Fin (f + 2) → Packet7C3NativeMode G L, if cond a then
          W * sym a * ((π.sign : ℂ) * (if a = ā ∘ π then S else 0)) else 0) =
        if cond (ā ∘ π) then W * sym (ā ∘ π) * ((π.sign : ℂ) * S) else 0 := by
      rw [Finset.sum_eq_single (ā ∘ π)]
      · simp only [if_true]
      · intro a _ ha
        simp [ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hπ]
    have hcondπ (π : Equiv.Perm (Fin (f + 2))) : cond (ā ∘ π) ↔ cond ā := by
      change InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta G.shell.p (α ∘ π)
        (q ∘ π) i) ↔ InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta G.shell.p α q i)
      rw [show (∑ i, infraredPhysicalMomenta G.shell.p (α ∘ π) (q ∘ π) i) =
        ∑ i, infraredPhysicalMomenta G.shell.p α q i from
          Equiv.sum_comp π (infraredPhysicalMomenta G.shell.p α q)]
    have hsq (π : Equiv.Perm (Fin (f + 2))) : (π.sign : ℂ) * (π.sign : ℂ) = 1 := by
      have h : ((Equiv.Perm.sign π : ℤˣ) : ℤ) * ((Equiv.Perm.sign π : ℤˣ) : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self]; rfl
      exact_mod_cast h
    have hfac : ((f + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    by_cases h0 : cond ā
    · have hc : InfraredReciprocalMomentum (jetWordMomentum G.shell.p
          (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α q) := by
        rw [← jetPhysicalMomentum_sum]; exact h0
      have hsym (π : Equiv.Perm (Fin (f + 2))) : sym (ā ∘ π) = (π.sign : ℂ) * sym ā :=
        JetKernel.symbol_permute K (f + 1) α q hc π
      have hsum : (∑ π : Equiv.Perm (Fin (f + 2)), if cond (ā ∘ π) then
          W * sym (ā ∘ π) * ((π.sign : ℂ) * S) else 0) =
          W * sym ā * S * ((f + 2).factorial : ℂ) := by
        calc _ = ∑ π : Equiv.Perm (Fin (f + 2)),
              W * sym ā * S * ((π.sign : ℂ) * (π.sign : ℂ)) := by
              refine Finset.sum_congr rfl fun π _ => ?_
              rw [if_pos ((hcondπ π).2 h0), hsym π]; ring
          _ = _ := by
              simp [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
              ring
      rw [hsum]
      change _ = S * (((L : ℂ) ^ 2) ^ (f + 1))⁻¹ * (if cond ā then sym ā else 0)
      rw [if_pos h0]
      simp only [W, mul_inv]
      field_simp
    · rw [Finset.sum_eq_zero fun π _ => by rw [if_neg (fun h => h0 ((hcondπ π).1 h))]]
      change _ = S * (((L : ℂ) ^ 2) ^ (f + 1))⁻¹ * (if cond ā then sym ā else 0)
      rw [if_neg h0, mul_zero]
  · intro f' _ hne
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · rw [map_smul, show TwoBlock.basis (irDim c L) =
        Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L))) from rfl,
        retainedCoordinate_eq_zero_of_card_ne hlen u _ (by omega), smul_zero]
    · rw [map_zero]

/-- The antiperiodization only involves `φ` generators: a retained support containing a generator
outside the `φ` block has vanishing coordinate. -/
theorem packet7C3CalibratedAntiperiodization_coord_eq_zero_of_not_phi
    (G : AdaptedInfraredCutoffData) (L : ℝ) (K : JetKernel G.shell.p)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L)))
    (hs : ∃ s ∈ u, ∀ (i : Fin (irDim (packet7InitialRadius G) L)) (p : Bool), phiIdx i p ≠ s) :
    (basis (irDim (packet7InitialRadius G) L)).coord u
      (packet7C3CalibratedAntiperiodization G L K) = 0 := by
  classical
  obtain ⟨s, hsu, hs⟩ := hs
  have hlen : 2 * (2 * irDim (packet7InitialRadius G) L) = 4 * irDim (packet7InitialRadius G) L := by
    omega
  unfold packet7C3CalibratedAntiperiodization packet7C3ModeSymbolPolynomial
  rw [map_sum]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs
  · rw [map_smul, show TwoBlock.basis (irDim (packet7InitialRadius G) L) =
      Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4 * irDim (packet7InitialRadius G) L)))
        from rfl]
    by_cases hc : u.card = f + 2
    · rw [retainedCoordinate_eq_det' hlen u hc]
      obtain ⟨j, hj⟩ : ∃ j, u.orderEmbOfFin hc j = s := by
        have : s ∈ Set.range (u.orderEmbOfFin hc) := by
          rw [Finset.range_orderEmbOfFin]; exact hsu
        exact this
      rw [Matrix.det_eq_zero_of_column_eq_zero j fun r => by
        simp only [Matrix.of_apply, hj, Function.comp_apply]
        unfold packet7C3NativeModeGenerator
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        rw [if_neg (hs _ _).symm, mul_zero], smul_zero]
    · rw [retainedCoordinate_eq_zero_of_card_ne hlen u _ hc, smul_zero]
  · rw [map_zero]

/-- The antiperiodization has no component of exterior degree below two. -/
theorem packet7C3CalibratedAntiperiodization_coord_eq_zero_of_card_lt
    (G : AdaptedInfraredCutoffData) (L : ℝ) (K : JetKernel G.shell.p)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hu : u.card < 2) :
    (basis (irDim (packet7InitialRadius G) L)).coord u
      (packet7C3CalibratedAntiperiodization G L K) = 0 := by
  classical
  have hlen : 2 * (2 * irDim (packet7InitialRadius G) L) = 4 * irDim (packet7InitialRadius G) L := by
    omega
  unfold packet7C3CalibratedAntiperiodization packet7C3ModeSymbolPolynomial
  rw [map_sum]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs
  · rw [map_smul, show TwoBlock.basis (irDim (packet7InitialRadius G) L) =
      Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4 * irDim (packet7InitialRadius G) L)))
        from rfl, retainedCoordinate_eq_zero_of_card_ne hlen u _ (by omega), smul_zero]
  · rw [map_zero]

end TiltedIsing.Impl.Reference.Packet7R1
