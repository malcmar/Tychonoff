import Mathlib.Tactic
import Tychonoff.Basic



/-! # Este archivo define bases, subbases y las topologías que generan. -/

/-! ## BASES. -/

/-! ### Definimos qué es una base sobre un conjunto X. -/

def es_base {X : Type*} (ℬ : Set (Set X)) : Prop := (∀ (x : X), ∃ B ∈ ℬ, x ∈ B) ∧
  ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∀ x ∈ B₁ ∩ B₂, ∃ B₃ ∈ ℬ, x ∈ B₃ ∧ B₃ ⊆ B₁ ∩ B₂


/- Esto no hace falta:
def abiertos_generados_base {X : Type*} (ℬ : Set (Set X)) (hBase : es_base ℬ) : Set (Set X)
  := {G | ∀ x ∈ G, ∃ B ∈ ℬ, x ∈ B ∧ B ⊆ G}
-/



-- Tenemos dos formas de definir la colección de los conjuntos generados por la base,
-- que después demostraremos que es una topología.
lemma abiertos_generados_base_sii {X : Type*} (ℬ : Set (Set X)) -- No hace falta (hBase : es_base ℬ)
  : {G | ∀ x ∈ G, ∃ B ∈ ℬ, x ∈ B ∧ B ⊆ G} = {⋃₀ℬ' | ℬ' ⊆ ℬ} := by
  ext G ; constructor <;> intro h
  · rw [Set.mem_ofPred] at *
    use {B | B ∈ ℬ ∧ B ⊆ G}       -- No hace falta usar el axioma de elección. Mirar esto y poner
    constructor                                                                 -- observación.
    · intro B hB ; rw [Set.mem_ofPred] at hB ; exact hB.left
    · ext a
      constructor <;> intro hₐ
      · obtain ⟨Bₐ,hBₐ⟩ := hₐ
        rw [Set.mem_ofPred] at hBₐ
        exact hBₐ.left.right hBₐ.right
      · specialize h a
        obtain ⟨Bₐ,hBₐ⟩ := h hₐ
        use Bₐ
        rw [Set.mem_ofPred]
        exact ⟨⟨hBₐ.left,hBₐ.right.right⟩,hBₐ.right.left⟩
  · rw [Set.mem_ofPred] at *
    intro a haG
    obtain ⟨ℬ_G,hℬ_G⟩ := h
    rw [← hℬ_G.right] at haG
    obtain ⟨Bₐ,hBₐ⟩ := haG
    use Bₐ
    constructor
    · exact hℬ_G.left hBₐ.left
    · constructor
      · exact hBₐ.right
      · intro b hb
        rw [← hℬ_G.right]
        use Bₐ
        exact ⟨hBₐ.left,hb⟩



-- Esta definición/demostración esta inacabada porque se hacía muy larga al trabajar
-- con la definición de abiertos como uniones de elementos de la base.
-- La definición/demostración bien hecha es et_generado_base y está más abajo.
@[instance_reducible]
def et_generado_base_mal {X : Type*} (ℬ : Set (Set X)) (hBase : es_base ℬ) : TopologicalSpace X where
  IsOpen := fun A => ∃ ℬ' ⊆ ℬ, A = ⋃₀ℬ' --{⋃₀ℬ' | ℬ' ⊆ ℬ}.Mem
  isOpen_univ := by
    use ℬ
    constructor
    · trivial
    · ext x
      constructor <;> intro h
      · obtain ⟨hBase₁,hBase₂⟩ := hBase
        specialize hBase₁ x
        exact hBase₁
      · trivial
  isOpen_inter := by
    intro G₁ G₂ hG₁ hG₂
    obtain ⟨ℬ₁,hℬ₁⟩ := hG₁
    obtain ⟨ℬ₂,hℬ₂⟩ := hG₂                --use ℬ₁ ∩ ℬ₂ esto estaría mal.
    have inter_elem_base : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∃ ℬ₁₂ ⊆ ℬ, B₁ ∩ B₂ = ⋃₀ℬ₁₂ := by sorry
    sorry
  isOpen_sUnion := by
    intro familia_abiertos hfamilia_abiertos
    use {B | B ⊆ ⋃₀ familia_abiertos ∧ B ∈ ℬ}
    constructor
    · intro B hB ; exact hB.right
    · sorry










/-! ### Aquí definimos la topología generada por una base en X y demostramos que en efecto
    ### es una topología.

    Usamos esta definición de abierto generado por la base:
    G es abierto sii ∀ x ∈ G, ∃ B ∈ ℬ, x ∈ B ∧ B ⊆ G

  Usamos el resultado auxiliar inter_contenido de Basic.lean
-/
@[instance_reducible]--Hay que poner esto para que no subraye en amarillo,pero no sé para qué sirve.
def et_generado_base {X : Type*} (ℬ : Set (Set X)) (hBase : es_base ℬ) : TopologicalSpace X where
  IsOpen := fun A => ∀ x ∈ A, ∃ B ∈ ℬ, x ∈ B ∧ B ⊆ A
  isOpen_univ := by
    intro x hx
    --unfold es_base at hBase
    obtain ⟨Bₓ,hxBₓ⟩ := hBase.left x
    use Bₓ
    refine ⟨hxBₓ.left,hxBₓ.right,?_⟩
    intro b hb ; trivial
  isOpen_inter := by           -- Aquí usamos la segunda propiedad de las bases.
    intro G₁ G₂ hG₁ hG₂
    intro x hxG₁G₂
    specialize hG₁ x ; specialize hG₁ hxG₁G₂.left
    specialize hG₂ x ; specialize hG₂ hxG₁G₂.right
    obtain ⟨B₁,hB₁⟩ := hG₁
    obtain ⟨B₂,hB₂⟩ := hG₂
    unfold es_base at hBase
    have : x ∈ B₁ ∩ B₂ := by exact ⟨hB₁.right.left,hB₂.right.left⟩
    obtain ⟨B₃,hB₃⟩ := hBase.right B₁ hB₁.left B₂ hB₂.left x this
    use B₃
    refine ⟨hB₃.left,hB₃.right.left,?_⟩
    trans B₁ ∩ B₂
    · exact hB₃.right.right
    · exact inter_contenido hB₁.right.right hB₂.right.right
  isOpen_sUnion := by
    intro FA hFA x hx
    obtain ⟨A,hA⟩ := hx
    specialize hFA A
    specialize hFA hA.left
    specialize hFA x
    specialize hFA hA.right
    obtain ⟨B,hB⟩ := hFA
    use B
    refine ⟨hB.left,hB.right.left,?_⟩
    trans A
    · exact hB.right.right
    · intro a ha ; use A ; exact ⟨hA.left,ha⟩



-- Los elementos de una base son abiertos en la topología que genera la base.
theorem elem_base_abierto {X : Type*} (ℬ : Set (Set X)) (hBase : es_base ℬ) :
  ∀ (B : Set X), B ∈ ℬ → (et_generado_base ℬ hBase).IsOpen B := by
    intro B₀ hB
    intro x hxB
    -- Puedo hacer unfold aquí de alguna manera?
    use B₀ -- Este use también resuelve automáticamente la conjunción que viene después.



/-! ## SUBBASES. -/

/-! ### Definimos qué es una subbase sobre un conjunto X. -/

def es_subbase {X : Type*} (𝒮 : Set (Set X)) : Prop := ∀ (x : X), ∃ S ∈ 𝒮, x ∈ S

/-! ### Definimos la colección de intersecciones finitas de una colección de conjuntos. -/

def inter_fin {X : Type*} (𝒮 : Set (Set X)) : Set (Set X) :=
  {B | ∃ ℱ ⊆ 𝒮, Set.Finite ℱ ∧ ℱ.Nonempty ∧ ⋂₀ ℱ = B}
#print Set.Nonempty --Podría definir yo mi propia versión.



-- Ahora usaremos algunos lemas auxilares (pertenece_unitario_sii y union_contenida).

/-! ### Demostramos que la colección las intersecciones finitas de los elementos
    ### de una subbase es una base.
-/
lemma inter_fin_base {X : Type*} (𝒮 : Set (Set X)) (hSubbase : es_subbase 𝒮)
  : es_base (inter_fin 𝒮) := by
  unfold es_base
  constructor
  · intro x
    unfold es_subbase at hSubbase
    specialize hSubbase x
    obtain ⟨S,hxS⟩ := hSubbase
    use S
    rw [Set.mem_ofPred]
    constructor
    · use {S}
      refine ⟨?_,Set.finite_singleton S,Set.singleton_nonempty S,?_⟩ --Encontrado en LeanSearch.
      · intro S' hS'
        rw [pertenece_unitario_sii S S'] at hS'
        rw [hS']
        exact hxS.left
      · ext s ; constructor <;> intro hs
        · specialize hs S
          apply hs
          rw [pertenece_unitario_sii S S]
        · intro S' hS'
          rw [pertenece_unitario_sii S S'] at hS'
          rw [hS']
          exact hs
    · exact hxS.right
  · intro B₁ hB₁ B₂ hB₂ x hxB₁B₂
    rw [Set.mem_ofPred] at hB₁ hB₂
    obtain ⟨ℱ₁,hℱ₁⟩ := hB₁
    obtain ⟨ℱ₂,hℱ₂⟩ := hB₂
    let ℱ₃ : Set (Set X) := ℱ₁ ∪ ℱ₂ --Usamos let en vez de have. Se usa la unión,no la intersección.
    use ⋂₀ ℱ₃
    rw [Set.mem_ofPred]
    refine ⟨?_,?_,?_⟩
    · use ℱ₃
      refine ⟨?_,?_,?_,rfl⟩
      · exact union_contenida hℱ₁.left hℱ₂.left
      · exact Set.Finite.union hℱ₁.right.left hℱ₂.right.left
      · unfold Set.Nonempty
        obtain ⟨F,hF⟩ := hℱ₁.right.right.left
        use F
        left ; exact hF
    · intro F hF
      obtain ⟨hxB₁,hxB₂⟩ := hxB₁B₂
      rw [← hℱ₁.right.right.right] at hxB₁
      rw [← hℱ₂.right.right.right] at hxB₂
      rcases hF with hF1 | hF2
      · specialize hxB₁ F
        exact hxB₁ hF1
      · specialize hxB₂ F
        exact hxB₂ hF2
    · rw [← hℱ₁.right.right.right]       -- De hecho, se cumple que ⋂₀ ℱ₃ = B₁ ∩ B₂
      rw [← hℱ₂.right.right.right]
      intro y hy
      have contenido1 : ℱ₁ ⊆ ℱ₃ := by intro F hF ; left ; exact hF
      have contenido2 : ℱ₂ ⊆ ℱ₃ := by intro F hF ; right ; exact hF
      constructor
      · intro F hF
        apply contenido1 at hF
        specialize hy F
        exact hy hF
      · intro F hF
        apply contenido2 at hF
        specialize hy F
        exact hy hF



/-! ### Aquí definimos la topología generada por una subbase en X usando et_generado_base
    ### y que la familia de las intersecciones finitas de 𝒮 es una base
    ### (demostrado con inter_fin_base).
-/
@[instance_reducible]
def et_generado_subbase {X : Type*} (𝒮 : Set (Set X)) (hSubbase : es_subbase 𝒮)
  : TopologicalSpace X :=
    et_generado_base (inter_fin 𝒮) (inter_fin_base 𝒮 hSubbase)



-- Por último, demostramos que todo elemento de una subbase es abierto en la topología
-- que genera la subbase.
theorem elem_subbase_abierto {X : Type*} (𝒮 : Set (Set X)) (hSubbase : es_subbase 𝒮)
  : ∀ (S : Set X), S ∈ 𝒮 → (et_generado_subbase 𝒮 hSubbase).IsOpen S := by
    intro S₀ hS₀_en_𝒮--Aquí podría hacer algún unfold para ver qué hay que demostrar más claramente?
    have : S₀ ∈ inter_fin 𝒮 := by
      unfold inter_fin
      rw [Set.mem_ofPred]
      use {S₀}
      refine ⟨?_,Set.finite_singleton S₀,?_,inter_unitario X S₀⟩
      · intro S₀' hS₀'
        rw [pertenece_unitario_sii S₀ S₀'] at hS₀'
        rw [hS₀']
        exact hS₀_en_𝒮
      · unfold Set.Nonempty
        use S₀
        --rw [pertenece_unitario_sii S₀ S₀]
        rfl
    intro x hxS₀ --Aquí podría hacer algún unfold para ver qué hay que demostrar más claramente?
    use S₀ --Este use también nos resuelve las dos conjunciones.

#check Set.finite_singleton
