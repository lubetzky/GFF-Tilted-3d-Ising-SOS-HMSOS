-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusGraph
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Planar lifts of connected quotient footprints (the encoder, step one)

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (Corollary 6.14 [`cor:history-joint-diagonal`]: "The limiting objects are finite plane objects") and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]).  A geometric
group of the finite-volume history lives on the torus `ℤ²/Γ`; its footprint is a set `S` of
quotient triangles (honeycomb vertices).  The group is *planar* when the connected component of
the preimage `π⁻¹ S` in the plane honeycomb, through a prescribed lift of a site, is finite
(equivalently `π` is injective on it: a component stable under a nonzero period is infinite, and
conversely a finite component embeds in the finite set `S`).  This file defines that component,
proves its translation covariance (`planarComponent_translate`), the planarity criterion
(`planarComponent_finite_iff_injOn`) and the path lifting property
(`quotientHex_image_planarComponent`: the component projects onto a connected `S`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising
open scoped Classical

noncomputable section

variable {L : AddSubgroup HexCoord}

/-- The preimage in the plane honeycomb of a set of quotient triangles. -/
def planarPreimage (L : AddSubgroup HexCoord) (S : Set (QuotientHexVertex L)) : Set HexVertex :=
  quotientHex L ⁻¹' S

/-- One honeycomb step inside the preimage. -/
def planarStep (L : AddSubgroup HexCoord) (S : Set (QuotientHexVertex L)) (a b : HexVertex) :
    Prop :=
  a ∈ planarPreimage L S ∧ b ∈ planarPreimage L S ∧ honeycomb.Adj a b

/-- The connected component of `v₀` in the honeycomb graph induced on `π⁻¹ S` (empty when
`v₀ ∉ π⁻¹ S`). -/
def planarComponent (L : AddSubgroup HexCoord) (S : Set (QuotientHexVertex L)) (v₀ : HexVertex) :
    Set HexVertex :=
  {v | v₀ ∈ planarPreimage L S ∧ Relation.ReflTransGen (planarStep L S) v₀ v}

theorem planarStep_symm (S : Set (QuotientHexVertex L)) {a b : HexVertex}
    (h : planarStep L S a b) : planarStep L S b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem mem_planarPreimage_of_mem_planarComponent {S : Set (QuotientHexVertex L)}
    {v₀ v : HexVertex} (h : v ∈ planarComponent L S v₀) : v ∈ planarPreimage L S := by
  obtain ⟨h0, h⟩ := h
  rcases h.cases_tail with rfl | ⟨c, _, hc⟩
  · exact h0
  · exact hc.2.1

theorem self_mem_planarComponent {S : Set (QuotientHexVertex L)} {v₀ : HexVertex}
    (h : v₀ ∈ planarPreimage L S) : v₀ ∈ planarComponent L S v₀ :=
  ⟨h, Relation.ReflTransGen.refl⟩

theorem reflTransGen_planarStep_symm (S : Set (QuotientHexVertex L)) {a b : HexVertex}
    (h : Relation.ReflTransGen (planarStep L S) a b) :
    Relation.ReflTransGen (planarStep L S) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (planarStep_symm S hbc) ih

/-- Components through two vertices of the same component coincide. -/
theorem planarComponent_eq_of_mem {S : Set (QuotientHexVertex L)} {v₀ v : HexVertex}
    (h : v ∈ planarComponent L S v₀) : planarComponent L S v = planarComponent L S v₀ := by
  have hv : v ∈ planarPreimage L S := mem_planarPreimage_of_mem_planarComponent h
  have hsymm : Relation.ReflTransGen (planarStep L S) v v₀ :=
    reflTransGen_planarStep_symm S h.2
  ext w
  constructor
  · rintro ⟨_, hw⟩
    exact ⟨h.1, h.2.trans hw⟩
  · rintro ⟨_, hw⟩
    exact ⟨hv, hsymm.trans hw⟩

theorem quotientHex_translateHex {γ : HexCoord} (hγ : γ ∈ L) (v : HexVertex) :
    quotientHex L (translateHex γ v) = quotientHex L v := by
  rw [quotientHex_eq_iff]
  refine ⟨?_, rfl⟩
  simpa [translateHex] using hγ

theorem planarPreimage_translateHex {S : Set (QuotientHexVertex L)} {γ : HexCoord} (hγ : γ ∈ L)
    (v : HexVertex) : translateHex γ v ∈ planarPreimage L S ↔ v ∈ planarPreimage L S := by
  simp only [planarPreimage, Set.mem_preimage, quotientHex_translateHex hγ]

theorem planarStep_translateHex {S : Set (QuotientHexVertex L)} {γ : HexCoord} (hγ : γ ∈ L)
    {a b : HexVertex} (h : planarStep L S a b) :
    planarStep L S (translateHex γ a) (translateHex γ b) :=
  ⟨(planarPreimage_translateHex hγ a).2 h.1, (planarPreimage_translateHex hγ b).2 h.2.1,
    honeycomb_adj_translateHex γ h.2.2⟩

theorem interfaceTranslateHex_injective (γ : HexCoord) : Function.Injective (translateHex γ) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [translateHex, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [add_right_cancel h1, h2]

theorem translateHex_neg_translateHex (γ : HexCoord) (v : HexVertex) :
    translateHex (-γ) (translateHex γ v) = v := by
  simp [translateHex]

theorem translateHex_translateHex_neg (γ : HexCoord) (v : HexVertex) :
    translateHex γ (translateHex (-γ) v) = v := by
  simp [translateHex]

/-- Translation covariance of the component under periods. -/
theorem planarComponent_translate (S : Set (QuotientHexVertex L)) {γ : HexCoord} (hγ : γ ∈ L)
    (v₀ : HexVertex) :
    planarComponent L S (translateHex γ v₀) = translateHex γ '' planarComponent L S v₀ := by
  ext v
  constructor
  · rintro ⟨h0, hv⟩
    have h0' : v₀ ∈ planarPreimage L S := (planarPreimage_translateHex hγ v₀).1 h0
    refine ⟨translateHex (-γ) v, ⟨h0', ?_⟩, translateHex_translateHex_neg γ v⟩
    have hmap : Relation.ReflTransGen (planarStep L S)
        (translateHex (-γ) (translateHex γ v₀)) (translateHex (-γ) v) :=
      Relation.ReflTransGen.lift (translateHex (-γ))
        (fun a b hab => planarStep_translateHex (neg_mem hγ) hab) _ _ hv
    rwa [translateHex_neg_translateHex] at hmap
  · rintro ⟨w, ⟨h0, hw⟩, rfl⟩
    exact ⟨(planarPreimage_translateHex hγ v₀).2 h0,
      Relation.ReflTransGen.lift (translateHex γ)
        (fun a b hab => planarStep_translateHex hγ hab) _ _ hw⟩

/-- A component stable under a nonzero period is infinite. -/
theorem planarComponent_infinite_of_translate {S : Set (QuotientHexVertex L)}
    {v₀ u : HexVertex} {γ : HexCoord} (hγ0 : γ ≠ 0)
    (hu : u ∈ planarComponent L S v₀)
    (hinv : translateHex γ '' planarComponent L S v₀ = planarComponent L S v₀) :
    (planarComponent L S v₀).Infinite := by
  have hmem : ∀ k : ℕ, translateHex (k • γ) u ∈ planarComponent L S v₀ := by
    intro k
    induction k with
    | zero => simpa [translateHex] using hu
    | succ k ih =>
      have h1 : translateHex (((k + 1 : ℕ)) • γ) u = translateHex γ (translateHex (k • γ) u) := by
        simp only [translateHex, succ_nsmul]
        refine Prod.ext ?_ rfl
        simp only
        abel
      rw [h1, ← hinv]
      exact ⟨_, ih, rfl⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => translateHex (k • γ) u) ?_ hmem
  intro k m hkm
  have h1 : (k • γ : HexCoord) = m • γ := by
    have := congrArg Prod.fst hkm
    simp only [translateHex] at this
    exact add_left_cancel this
  have h2 : (k : ℤ) * γ.1 = (m : ℤ) * γ.1 := by
    have := congrArg Prod.fst h1
    simpa [nsmul_eq_mul] using this
  have h3 : (k : ℤ) * γ.2 = (m : ℤ) * γ.2 := by
    have := congrArg Prod.snd h1
    simpa [nsmul_eq_mul] using this
  by_cases h : γ.1 = 0
  · have hγ2 : γ.2 ≠ 0 := fun h' => hγ0 (Prod.ext h h')
    exact_mod_cast mul_right_cancel₀ hγ2 h3
  · exact_mod_cast mul_right_cancel₀ h h2

/-- Planarity criterion, one direction: a finite component embeds in the quotient. -/
theorem planarComponent_injOn_of_finite {S : Set (QuotientHexVertex L)} {v₀ : HexVertex}
    (hfin : (planarComponent L S v₀).Finite) :
    Set.InjOn (quotientHex L) (planarComponent L S v₀) := by
  intro u hu w hw huw
  by_contra hne
  have hmem := (quotientHex_eq_iff L w u).1 huw.symm
  set γ : HexCoord := w.1 - u.1 with hγdef
  have hγ : γ ∈ L := hmem.1
  have hw' : translateHex γ u = w := by
    refine Prod.ext ?_ hmem.2.symm
    simp [translateHex, hγdef]
  have hγ0 : γ ≠ 0 := by
    intro h0
    apply hne
    rw [← hw']
    simp [translateHex, h0]
  have hinv : translateHex γ '' planarComponent L S v₀ = planarComponent L S v₀ := by
    have e1 := planarComponent_translate S hγ u
    rw [planarComponent_eq_of_mem hu, hw', planarComponent_eq_of_mem hw] at e1
    exact e1.symm
  exact (planarComponent_infinite_of_translate hγ0 hu hinv) hfin

/-- Planarity criterion, converse: a component on which `π` is injective is finite. -/
theorem planarComponent_finite_of_injOn {S : Set (QuotientHexVertex L)} (hS : S.Finite)
    {v₀ : HexVertex} (hinj : Set.InjOn (quotientHex L) (planarComponent L S v₀)) :
    (planarComponent L S v₀).Finite := by
  refine Set.Finite.of_finite_image (f := quotientHex L) (hS.subset ?_) hinj
  rintro _ ⟨v, hv, rfl⟩
  exact mem_planarPreimage_of_mem_planarComponent hv

/-- The planarity criterion: for a finite footprint, the component is finite iff the quotient map
is injective on it. -/
theorem planarComponent_finite_iff_injOn {S : Set (QuotientHexVertex L)} (hS : S.Finite)
    (v₀ : HexVertex) :
    (planarComponent L S v₀).Finite ↔ Set.InjOn (quotientHex L) (planarComponent L S v₀) :=
  ⟨planarComponent_injOn_of_finite, planarComponent_finite_of_injOn hS⟩

/-- Path lifting: the component through any lift of a vertex of a connected quotient footprint
projects onto the whole footprint. -/
theorem quotientHex_image_planarComponent {S : Set (QuotientHexVertex L)}
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen
      (fun u v => u ∈ S ∧ v ∈ S ∧ (quotientHoneycomb L).Adj u v) a b)
    {v₀ : HexVertex} (h0 : v₀ ∈ planarPreimage L S) :
    quotientHex L '' planarComponent L S v₀ = S := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_planarPreimage_of_mem_planarComponent hv
  · intro hw
    have key : ∀ b, Relation.ReflTransGen
        (fun u v => u ∈ S ∧ v ∈ S ∧ (quotientHoneycomb L).Adj u v) (quotientHex L v₀) b →
        ∃ u ∈ planarComponent L S v₀, quotientHex L u = b := by
      intro b hb
      induction hb with
      | refl => exact ⟨v₀, self_mem_planarComponent h0, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨u, hu, hπ⟩ := ih
        obtain ⟨hbS, hcS, hadj⟩ := hbc
        obtain ⟨a', b', ha', hb', hab'⟩ := (quotientHoneycomb_adj_iff L b c).1 hadj
        have hm := (quotientHex_eq_iff L u a').1 (hπ.trans ha'.symm)
        set γ : HexCoord := u.1 - a'.1 with hγdef
        have hγ : γ ∈ L := hm.1
        have hu' : translateHex γ a' = u := by
          refine Prod.ext ?_ hm.2.symm
          simp [translateHex, hγdef]
        have hadj2 : honeycomb.Adj u (translateHex γ b') := by
          have := honeycomb_adj_translateHex γ hab'
          rwa [hu'] at this
        have hπc : quotientHex L (translateHex γ b') = c := by
          rw [quotientHex_translateHex hγ, hb']
        refine ⟨translateHex γ b', ?_, hπc⟩
        refine ⟨hu.1, Relation.ReflTransGen.tail hu.2 ⟨?_, ?_, hadj2⟩⟩
        · exact mem_planarPreimage_of_mem_planarComponent hu
        · show quotientHex L (translateHex γ b') ∈ S
          rw [hπc]; exact hcS
    obtain ⟨u, hu, hπ⟩ := key w (hconn _ h0 w hw)
    exact ⟨u, hu, hπ⟩

/-! ### Relative sites and the planarity predicate at a site -/

/-- The sites (black triangles) of the planar component of the footprint through the black
triangle over the site `x`, as offsets from `x`. -/
def planarRelativeSites (L : AddSubgroup HexCoord) (S : Set (QuotientHexVertex L))
    (x : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {z | blackVertex (x + z) ∈ planarComponent L S (blackVertex x)}

/-- The group with footprint `S` is planar at the site `x`: the planar component through the
black triangle over `x` is finite. -/
def PlanarAt (L : AddSubgroup HexCoord) (S : Set (QuotientHexVertex L)) (x : ℤ × ℤ) : Prop :=
  (planarComponent L S (blackVertex x)).Finite

/-- The relative planar pattern: the finite set of offsets (empty when not planar). -/
def planarRelativePattern (L : AddSubgroup HexCoord) (S : Set (QuotientHexVertex L))
    (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if h : (planarRelativeSites L S x).Finite then h.toFinset else ∅

theorem blackVertex_add_eq_translateHex (x γ : ℤ × ℤ) :
    blackVertex (x + γ) = translateHex γ (blackVertex x) := rfl

/-- The relative sites are invariant under shifting the base site by a period. -/
theorem planarRelativeSites_add_period (S : Set (QuotientHexVertex L)) {γ : HexCoord}
    (hγ : γ ∈ L) (x : ℤ × ℤ) :
    planarRelativeSites L S (x + γ) = planarRelativeSites L S x := by
  ext z
  simp only [planarRelativeSites, Set.mem_ofPred_eq]
  have e : blackVertex (x + γ + z) = translateHex γ (blackVertex (x + z)) := by
    rw [add_right_comm]; rfl
  rw [e, blackVertex_add_eq_translateHex, planarComponent_translate S hγ]
  exact (interfaceTranslateHex_injective γ).mem_set_image

theorem planarAt_add_period (S : Set (QuotientHexVertex L)) {γ : HexCoord} (hγ : γ ∈ L)
    (x : ℤ × ℤ) : PlanarAt L S (x + γ) ↔ PlanarAt L S x := by
  unfold PlanarAt
  rw [blackVertex_add_eq_translateHex, planarComponent_translate S hγ]
  exact Set.finite_image_iff (interfaceTranslateHex_injective γ).injOn

theorem planarRelativePattern_add_period (S : Set (QuotientHexVertex L)) {γ : HexCoord}
    (hγ : γ ∈ L) (x : ℤ × ℤ) :
    planarRelativePattern L S (x + γ) = planarRelativePattern L S x := by
  unfold planarRelativePattern
  rw [planarRelativeSites_add_period S hγ]

theorem zero_mem_planarRelativeSites {S : Set (QuotientHexVertex L)} {x : ℤ × ℤ}
    (h : blackVertex x ∈ planarPreimage L S) : (0 : ℤ × ℤ) ∈ planarRelativeSites L S x := by
  simpa [planarRelativeSites] using self_mem_planarComponent h

end

end TiltedIsing.Impl.Interface
