import Wetgeving.Rijk.Grondwet.H05.Bestuur
import Wetgeving.Rijk.Waterwet.H03.Deltacommissaris

/-!
# Waterwet, hoofdstuk 4a: het deltaprogramma (art. 4.9 en 4.10)

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>
-/

namespace Wetgeving.Waterwet

/-- Wat in het deltaprogramma staat (art. 4.9 lid 2–4). -/
@[artikel "4.9" 2, artikel "4.9" 3, artikel "4.9" 4]
inductive Programmaonderdeel where
  /-- Lid 2 onder a: tegen overstromingen en waterschaarste; `nationaalBelang`. -/
  | veiligheidEnZoetwater (nationaalBelang : Bool)
  /-- Lid 2 onder b: voor de kwaliteit van watersystemen; `deelVanOpgave`: onderdeel van de opgaven voor waterveiligheid en zoetwater. -/
  | waterkwaliteit (deelVanOpgave : Bool)
  /-- Lid 3: een ambitie op een ander beleidsterrein, zoals natuur of recreatie. -/
  | ambitie (tenKosteVanOpgaven : Bool)
  /-- Lid 4: onderzoek voor deze maatregelen. -/
  | onderzoek
  deriving DecidableEq, Repr

/-- Art. 4.9 lid 2–4: hoort dit in het programma? -/
@[artikel "4.9" 2, artikel "4.9" 3, artikel "4.9" 4]
def Programmaonderdeel.mag : Programmaonderdeel → Bool
  | .veiligheidEnZoetwater nationaalBelang => nationaalBelang
  | .waterkwaliteit deelVanOpgave => deelVanOpgave
  | .ambitie tenKoste => !tenKoste
  | .onderzoek => true

/-- **Natuur mag meeliften op een dijkversterking, maar niet ten koste van de veiligheid.** Een maatregel van alleen lokaal belang, of schoner water zonder band met veiligheid of zoetwater, hoort er niet in. -/
theorem programmaonderdeel_grenzen (b : Bool) : (Programmaonderdeel.ambitie b).mag = !b ∧ (Programmaonderdeel.veiligheidEnZoetwater b).mag = b ∧ (Programmaonderdeel.waterkwaliteit b).mag = b ∧ Programmaonderdeel.onderzoek.mag = true := ⟨rfl, rfl, rfl, rfl⟩

/-- Hoe precies het programma over een jaar is (art. 4.9 lid 5). -/
@[artikel "4.9" 5]
inductive Detail where
  /-- Zo gedetailleerd als redelijkerwijs mogelijk: maatregelen en middelen. -/
  | uitgewerkt
  /-- Alleen soorten maatregelen en vermoedelijke middelen, bij ongewijzigd beleid. -/
  | indicatief
  deriving DecidableEq, Repr

/-- Art. 4.9 lid 5: hoe precies het deltaprogramma bij de begroting van `begrotingsjaar` over `jaar` is; `none`: het zegt daar niets over. Interpretatiekeuze: "de eerstvolgende zes jaren" begint met het begrotingsjaar zelf, omdat het programma bij die begroting hoort (art. 4.10 lid 1). -/
@[artikel "4.9" 5]
def art4_9_lid5_detail (begrotingsjaar jaar : Nat) : Option Detail :=
  if jaar < begrotingsjaar then none else if jaar < begrotingsjaar + 6 then some .uitgewerkt else if jaar < begrotingsjaar + 18 then some .indicatief else none

/-- **Het programma kijkt achttien jaar vooruit**: bij de begroting van 2027 precies tot en met 2032 en in grote lijnen tot en met 2044. -/
theorem detail_grenzen : [2026, 2027, 2032, 2033, 2044, 2045].map (art4_9_lid5_detail 2027) = [none, some .uitgewerkt, some .uitgewerkt, some .indicatief, some .indicatief, none] := by decide

/-- Wat het programma verder moet laten zien (art. 4.9 lid 5–7). -/
@[artikel "4.9" 5, artikel "4.9" 6, artikel "4.9" 7]
structure Deltaprogramma where
  onderdelen : List Programmaonderdeel
  /-- Lid 5 onder a: beheer en onderhoud apart van aanleg. -/
  beheerApartVanAanleg : Bool
  /-- Lid 5 onder b: hoe ambities worden gefinancierd. -/
  financieringAmbities : Bool
  /-- Lid 6: de bijdrage aan de nationale omgevingsvisie. -/
  bijdrageOmgevingsvisie : Bool
  /-- Lid 7: hoe met het voorstel en de adviezen van de deltacommissaris rekening is gehouden. -/
  reactieDeltacommissaris : Bool
  deriving DecidableEq, Repr

vereist Omgevingswet art "3.1" lid 3 voor Deltaprogramma omdat "lid 6: de hoofdzaken van het beleid in de nationale omgevingsvisie"

/-- Een onderdeel dat als ambitie op een ander terrein is opgenomen (art. 4.9 lid 3). -/
def Programmaonderdeel.isAmbitie : Programmaonderdeel → Bool
  | .ambitie _ => true
  | .veiligheidEnZoetwater _ | .waterkwaliteit _ | .onderzoek => false

/-- Art. 4.9 lid 2–7: voldoet het programma aan de wet? De financiering van ambities is alleen nodig als er ambities zijn. -/
@[artikel "4.9" 2, artikel "4.9" 3, artikel "4.9" 5, artikel "4.9" 6, artikel "4.9" 7]
def Deltaprogramma.voldoet (p : Deltaprogramma) : Bool :=
  p.onderdelen.all (·.mag) && p.beheerApartVanAanleg && (p.financieringAmbities || !p.onderdelen.any (·.isAmbitie)) && p.bijdrageOmgevingsvisie && p.reactieDeltacommissaris

/-- **De minister mag van het voorstel van de deltacommissaris afwijken, maar moet zeggen wat ermee is gedaan.** Daarvoor moet dat voorstel er zijn. Zonder ambities hoeft er niets over hun financiering in te staan. -/
theorem deltaprogramma_eisen (a b c d k : Bool) (t : Taakvervulling) : (Deltaprogramma.mk [.onderzoek] a b c d).voldoet = (a && c && d) ∧ (Deltaprogramma.mk [.onderzoek, .ambitie k] a b c d).voldoet = (!k && a && b && c && d) ∧
    (Deltaprogramma.mk [.onderzoek] a b c false).voldoet = false ∧ (t.volledig = true → t.voorstelAanMinisters = true) := by
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl
  · simp only [Taakvervulling.volledig, Bool.and_eq_true] at h; exact h.1.1

/-- Art. 4.10 lid 1: is het programma op tijd aangeboden? Gelijktijdig met de begroting van het deltafonds. -/
@[artikel "4.10" 1]
def art4_10_lid1_tijdig (aangeboden begrotingIngediend : Dag) : Bool := aangeboden == begrotingIngediend

/-- **Het deltaprogramma komt op Prinsjesdag**, want de begroting moet dan worden ingediend (art. 65 en 105 lid 2 Grondwet). Voor 2027 was dat 15 september 2026. -/
theorem deltaprogramma_prinsjesdag (jaar : Nat) (w : Option Dag) (aangeboden begroting : Dag) (h : Grondwet.art105_lid2_tijdig jaar w begroting = true) :
    (art4_10_lid1_tijdig aangeboden begroting = true ↔ aangeboden = Grondwet.art65_dag jaar w) ∧ Grondwet.art65_dag 2026 none = Datum.nr ⟨2026, 9, 15⟩ := by
  refine ⟨?_, by decide +kernel⟩
  simp only [Grondwet.art105_lid2_tijdig, decide_eq_true_eq] at h
  simp [art4_10_lid1_tijdig, h]

/-- Art. 4.10 lid 2 en 3: wat bij het deltaprogramma hoort: het programma zelf en de gevolgtrekkingen die de minister na het debat schriftelijk aan de Staten-Generaal meldt. -/
@[artikel "4.10" 2, artikel "4.10" 3]
def art4_10_lid3_programma {α : Type} (aangeboden gevolgtrekkingen : List α) (schriftelijkGemeld : Bool) : List α := aangeboden ++ if schriftelijkGemeld then gevolgtrekkingen else []

/-- Een toezegging in het debat wordt pas deel van het programma als de minister haar op papier zet. -/
theorem gevolgtrekking_schriftelijk (p g : List Nat) : art4_10_lid3_programma p g false = p ∧ art4_10_lid3_programma p g true = p ++ g := by simp [art4_10_lid3_programma]

end Wetgeving.Waterwet
