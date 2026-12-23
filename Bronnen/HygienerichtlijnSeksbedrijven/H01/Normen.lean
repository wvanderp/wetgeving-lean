import Basis.Looptijd

/-!
# Hygiënerichtlijn voor seksbedrijven en sekswerkers (RIVM/LCHV)

Bron: de richtlijn op rivm.nl en de normenlijst van 14 juni 2024. De richtlijn is in 2018 volledig
herzien en op 19 januari 2019 gepubliceerd. Een kopie van 9 februari 2024 is niet gevonden.
APV 3:15 lid 2 onder a verwijst naar "de algemene eisen die hiervoor in de branche gelden".
-/

namespace Bronnen.HygienerichtlijnSeksbedrijven

open Wetgeving

/-- Een wijziging sinds de herziening, volgens de verantwoording van de richtlijn. -/
structure Wijziging where
  jaar : Nat
  maand : Nat
  onderwerp : String
  /-- Raakt de wijziging volgens de omschrijving de normen zelf, of alleen verwijzingen? -/
  inhoudelijk : Bool
  deriving DecidableEq, Repr

/-- De verantwoording geeft alleen maanden, geen dagen. -/
def wijzigingen : List Wijziging := [
  ⟨2019, 7, "omgezet naar webtekst", false⟩,
  ⟨2021, 9, "voorlichting", true⟩,
  ⟨2021, 10, "verwijzing naar NVZ-lijst verwijderd", false⟩,
  ⟨2023, 1, "desinfecteren van oppervlakken en materialen", true⟩,
  ⟨2024, 2, "verwijzingen naar Bbl en Bal door de Omgevingswet", false⟩,
  ⟨2025, 9, "toegankelijkheid van de pagina", false⟩]

/-- De laatste inhoudelijke wijziging is van januari 2023. Of de aanpassing van februari 2024 al op
9 februari was doorgevoerd, is onbekend, maar zij betreft alleen verwijzingen. -/
theorem laatsteInhoudelijke :
    ((wijzigingen.filter (·.inhoudelijk)).getLast?.map fun w => (w.jaar, w.maand)) =
      some (2023, 1) := by decide

/-- Hoe een norm in de inrichting is ingevuld. -/
inductive Invulling where
  | nageleefd
  /-- De norm is hier niet van toepassing, bijvoorbeeld omdat er geen badwater is. -/
  | nietVanToepassing
  /-- Een andere werkwijze; de GGD-inspecteur bepaalt of zij vergelijkbaar of beter is. -/
  | alternatief (vergelijkbaarOfBeterVolgensGGD : Bool)
  | nietNageleefd
  deriving DecidableEq, Repr

/-- Leeswijzer: afwijken van een norm mag alleen met een vergelijkbaar of beter alternatief. -/
def Invulling.voldoet : Invulling → Bool
  | .nageleefd | .nietVanToepassing => true
  | .alternatief ok => ok
  | .nietNageleefd => false

/-- De normen waarvan naleving aan de inrichting of de administratie te zien is. De lijst is een
selectie; de overige normen gaan vooral over persoonlijk handelen. -/
inductive Norm where
  /-- Par. 2.4: in of vlakbij de ruimte goedgekeurde condooms (CE) en glijmiddel. -/
  | condoomsEnGlijmiddel
  /-- Par. 3.2: werken volgens een schoonmaakschema. -/
  | schoonmaakschema
  /-- Alleen door het Ctgb toegelaten desinfectiemiddel. -/
  | toegelatenDesinfectiemiddel
  /-- Wasgoed met lichaamsvloeistoffen op 60 °C, tenzij het wasvoorschrift dat uitsluit. -/
  | wassenOp60Graden
  /-- Afvalbakken met plastic zak, dagelijks geleegd. -/
  | afvalbakkenGeleegd
  /-- Scherp afval in een naaldcontainer met UN-keurmerk. -/
  | naaldcontainer
  /-- Minstens één EHBO-trommel volgens het Oranje Kruis. -/
  | ehboTrommel
  /-- Voldoende ventilatie; onderhoud in het schoonmaakschema. -/
  | ventilatie
  /-- Matras- en kussenhoezen die geen vocht doorlaten. -/
  | vochtdichteHoezen
  /-- In of vlakbij de ruimte een wastafel met warm en koud water, zeepdispenser en papieren
  handdoeken. -/
  | wastafel
  /-- Minstens één douchegelegenheid. -/
  | douche
  deriving DecidableEq, Repr

def Norm.alle : List Norm :=
  [.condoomsEnGlijmiddel, .schoonmaakschema, .toegelatenDesinfectiemiddel, .wassenOp60Graden,
    .afvalbakkenGeleegd, .naaldcontainer, .ehboTrommel, .ventilatie, .vochtdichteHoezen, .wastafel,
    .douche]

theorem Norm.mem_alle (n : Norm) : n ∈ Norm.alle := by cases n <;> decide

/-- **Koppelpunt APV 3:15 lid 2 onder a** (`hygiëneVolgensBrancheEnControleerbaar`): elke
uitgeschreven norm is ingevuld, de overige normen zijn beoordeeld en dit is controleerbaar. Of
deze richtlijn de "algemene eisen in de branche" bevat, volgt uit de toelichting bij de APV, die
naar de voorganger van september 2013 verwijst. -/
def hygiëneVolgensRichtlijn (invulling : Norm → Invulling) (overigeNormenVoldoen : Bool)
    (controleerbaar : Bool) : Bool :=
  Norm.alle.all (fun n => (invulling n).voldoet) && overigeNormenVoldoen && controleerbaar

/-- Eén niet nageleefde norm is genoeg om niet te voldoen. -/
theorem nietNageleefd (inv : Norm → Invulling) (n : Norm) (o c : Bool)
    (h : (inv n).voldoet = false) : hygiëneVolgensRichtlijn inv o c = false := by
  have : Norm.alle.all (fun n => (inv n).voldoet) = false :=
    List.all_eq_false.2 ⟨n, n.mem_alle, by simp [h]⟩
  simp [hygiëneVolgensRichtlijn, this]

/-- Een goedgekeurd alternatief mag; naleving die niet controleerbaar is, voldoet niet. -/
example : hygiëneVolgensRichtlijn (fun _ => .alternatief true) true true = true ∧
    hygiëneVolgensRichtlijn (fun _ => .nageleefd) true false = false := by decide

end Bronnen.HygienerichtlijnSeksbedrijven
