import Mathlib.Tactic

/-! # En este archivo definimos la compacidad y demostramos que se preserva por aplicaciones
    # sobreyectivas y continuas.
-/



/-! # Definiciones.

  Usamos la siguiente notación:
   - R -> recubrimiento.
   - RA -> recubrimiento abierto.
   - RAF -> recubrimiento abierto finito.

 -/

-- En la siguiente definición (y en algunas de las siguientes) ponemos la variable X entre llaves {}
-- porque se puede deducir a partir de R.
def recubrimiento {X : Type*} (R : Set (Set X)) : Prop := Set.univ ⊆ (⋃₀ R)
-- Lean infiere el tipo de Set.univ porque tiene que ser del mismo tipo que ⋃₀ R,
-- es decir, de tipo Set X.
#check Set.univ -- La variable de Set.univ es implícita, se tiene que deducir del contexto.
                -- En el caso de arriba, es X.

def familia_abiertos {X : Type*} [TopologicalSpace X] (F : Set (Set X)) : Prop :=
  ∀ (G : Set X), G ∈ F → IsOpen G

def recubrimiento_abierto {X : Type*} [TopologicalSpace X] (RA : Set (Set X)) : Prop :=
  recubrimiento RA ∧ familia_abiertos RA

-- Usamos Set.Finite para expresar que un conjunto es finito.
def compacto (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (RA : Set (Set X)), recubrimiento_abierto RA →
    ∃ (RAF : Set (Set X)), RAF ⊆ RA ∧ Set.Finite RAF ∧ recubrimiento RAF



#check Set.Finite
#check compacto






/-! ## Definiciones y lemas auxiliares. Esto tendría que ponerlo en un archivo aparte. -/

def preimagen {A B : Type*} (f : A -> B) (S : Set B) : Set A := Set.ofPred (fun x => ((f x) ∈ S))

def imagen {A B : Type*} (f : A -> B) (S : Set A) : Set B := Set.ofPred (fun y => ∃ (x : A), x ∈ S ∧ f x = y)

#check Set.ofPred -- Set A no es definicionalmente igual a A → Prop ?

-- Este es un lema auxiliar. La preimagen de la unión es igual a la unión de las preimágenes.
lemma union_pre {A B : Type*} (f : A -> B) (F : Set (Set B)) : preimagen f (⋃₀F) = ⋃₀{preimagen f S | S ∈ F} := by
  ext a
  constructor <;> intro h
  · unfold preimagen at h
    obtain ⟨B1,hB1⟩ := h
    use preimagen f B1
    constructor
    · use B1
      constructor
      · exact hB1.left
      · rfl
    · unfold preimagen
      exact hB1.right
  · unfold preimagen
    rw [Set.mem_ofPred]
    obtain ⟨A1,hA1⟩ := h
    obtain ⟨hA1₁,hA1₂⟩ := hA1
    rw [Set.mem_ofPred] at hA1₁
    obtain ⟨S,hS⟩ := hA1₁
    use S
    constructor
    · exact hS.left
    · rw [← hS.right] at hA1₂
      unfold preimagen at hA1₂
      rw [Set.mem_ofPred] at hA1₂
      exact hA1₂


def sobreyectiva {X Y : Type*} (f : X → Y) : Prop := ∀ (y : Y), ∃ (x : X), f x = y

def continua {X Y : Type*} [espX : TopologicalSpace X] [espY : TopologicalSpace Y] (f : X → Y) : Prop := ∀ (G : Set Y), espY.IsOpen G → espX.IsOpen (preimagen f G)

#check (continua)
#check (@continua)



/-! ## Ahora demostremos que si un espacio topológico X es compacto y existe una función
    ## sobreyectiva y continua de X en otro espacio topológico Y, entonces Y es compacto.
    ## Esto implica que la compacidad es un invariante topológico.
-/

-- Esta demostración todavía no la he acabado. Estoy pensando cómo hacerla mejor.
-- Un problema es que necesito saber que si un conjunto es finito, su imagen por una función también es finito.
-- Pero como estoy usando mi propia definición de preimagen, no puedo usar el resultado de Mathlib.
theorem comp_inv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hc : continua f) (hs : sobreyectiva f) (hcx : compacto X) : compacto Y := by
  unfold compacto
  intro RA h
  have hr : recubrimiento_abierto {preimagen f G | G ∈ RA} := by
    unfold recubrimiento_abierto
    constructor
    · unfold recubrimiento
      rw [← union_pre f RA]
      unfold recubrimiento_abierto at h
      obtain ⟨h₁,h₂⟩ := h
      unfold recubrimiento at h₁
      unfold preimagen
      intro x h
      rw [Set.mem_ofPred]
      have : f x ∈ Set.univ := by trivial
      exact h₁ this
    · unfold familia_abiertos
      intro A hA
      rw [Set.mem_ofPred] at hA
      obtain ⟨G,hG⟩ := hA
      obtain ⟨hG₁,hG₂⟩ := hG
      have : IsOpen G := by
        unfold recubrimiento_abierto at h
        exact h.right G hG₁
      unfold continua at hc
      specialize hc G this
      rw [hG₂] at hc
      exact hc
  obtain ⟨rafX,hrafX⟩ := hcx {preimagen f G | G ∈ RA} hr
  use {imagen f R | R ∈ rafX}
  refine ⟨?_,?_,?_⟩
  · intro R hR
    rw [Set.mem_ofPred] at hR
    sorry -- Aquí hay que usar la sobreyectividad de f.
  · sorry
  · sorry



#check (comp_inv)
