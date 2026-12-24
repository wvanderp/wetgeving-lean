import Wetgeving.Rijk.Gemeentewet.H01.Begripsbepalingen
import Wetgeving.Rijk.Gemeentewet.H15.Belastingen
import Wetgeving.Rijk.Grondwet.H07.Decentraal

/-!
# Gemeentewet, hoofdstuk XV: de belastingverordening en het gesloten stelsel (art. 216–219, 229c, 243, 244 en 257)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- Art. 216: alleen de raad voert een belasting in, wijzigt haar of schaft haar af, en alleen bij belastingverordening. -/
@[artikel "216"]
def art216_geldig (door : Orgaan) (bijBelastingverordening : Bool) : Bool := door == .raad && bijBelastingverordening

/-- Art. 217: wat een belastingverordening vermeldt "in de daartoe leidende gevallen". -/
@[artikel "217"]
inductive Verordeningselement where
  | belastingplichtige | voorwerp | belastbaarFeit | heffingsmaatstaf | tarief | ingang | beeindiging
  /-- "hetgeen overigens voor de heffing en de invordering van belang is". -/
  | overigens
  deriving DecidableEq, Repr

/-- Art. 217: wat ontbreekt. Welke elementen in dit geval nodig zijn, is invoer: een belasting zonder einddatum hoeft geen
beëindiging te vermelden. -/
@[artikel "217"]
def art217_ontbreekt (nodig vermeld : List Verordeningselement) : List Verordeningselement := nodig.filter (!vermeld.contains ·)

theorem art217_compleet (nodig vermeld : List Verordeningselement) :
    art217_ontbreekt nodig vermeld = [] ↔ ∀ e ∈ nodig, e ∈ vermeld := by
  simp [art217_ontbreekt, List.filter_eq_nil_iff]

/-! ## Art. 219: gesloten stelsel -/

/-- De belastingen uit § 2 en § 3 van dit hoofdstuk. -/
@[artikel "219" 1]
inductive GemeentelijkeBelasting where
  | onroerendezaak      -- art. 220
  | ruimte              -- art. 221: roerende woon- en bedrijfsruimten
  | baat                -- art. 222
  | forensen            -- art. 223
  | toeristen           -- art. 224
  | parkeren            -- art. 225
  | honden              -- art. 226
  | reclame             -- art. 227
  | precario            -- art. 228
  | riool               -- art. 228a
  | rechten             -- art. 229
  deriving DecidableEq, Repr

/-- Art. 219 lid 1: een belasting mag alleen uit dit hoofdstuk komen (`some b`) of uit een andere wet. -/
@[artikel "219" 1]
def art219_lid1_magHeffen (uitDitHoofdstuk : Option GemeentelijkeBelasting) (krachtensAndereWet : Bool) : Bool :=
  uitDitHoofdstuk.isSome || krachtensAndereWet

vereist Grondwet art "132" lid 6 voor art219_lid1_magHeffen omdat "de wet bepaalt welke belastingen gemeenten kunnen heffen"

/-- Een zelfbedachte belasting mag niet, ook niet met de beste maatstaf. Dat past bij art. 132 lid 6 van de Grondwet: een lagere
regeling is als grondslag niet genoeg. -/
theorem art219_geslotenStelsel :
    art219_lid1_magHeffen none false = false ∧ Grondwet.art132_lid6_belastingen.nageleefd none = false := by decide

/-- Waarnaar geheven wordt. -/
@[artikel "219" 2]
inductive Heffingsmaatstaf where
  | inkomen | winst | vermogen
  /-- Een andere maatstaf uit de verordening, zoals een aantal, oppervlakte, duur of de waarde van één zaak. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 219 lid 2: de verordening kiest de maatstaf, maar het bedrag mag niet afhangen van inkomen, winst of vermogen.
`eigenRegel`: § 2, § 3 of een andere wet schrijft een maatstaf voor.
Interpretatiekeuze: "behoudens" laat alleen de vrije keuze wijken; het verbod blijft dan staan. Wie "behoudens" ook op het verbod
betrekt, laat een andere wet wel een inkomensafhankelijke belasting regelen. -/
@[artikel "219" 2]
def art219_lid2_toegestaan (eigenRegel volgtEigenRegel : Bool) (m : Heffingsmaatstaf) : Bool :=
  m == .andere && (!eigenRegel || volgtEigenRegel)

/-- De draagkracht mag dus niet in het tarief zitten; kwijtschelding (art. 255) houdt er wel rekening mee. -/
theorem art219_nietNaarDraagkracht (e v : Bool) (m : Heffingsmaatstaf) (h : m ≠ .andere) : art219_lid2_toegestaan e v m = false := by
  cases m <;> simp_all [art219_lid2_toegestaan]

/-! ## Nadere regels en vrijstellingen -/

/-- Art. 229c en 257: voor welk onderwerp een algemene maatregel van bestuur nadere regels kan geven. -/
@[artikel "229c", artikel "257"]
inductive NadereRegel where
  /-- Art. 229c: over de belastingen van § 2 en § 3 zelf. -/
  | belastingZelf
  /-- Art. 257: over heffing en invordering van de onroerende-zaakbelastingen. -/
  | heffingOnroerendezaak
  /-- Art. 257: andere regels die § 4 aanvullen, voor alle gemeentelijke belastingen. -/
  | aanvullingHeffing
  deriving DecidableEq, Repr

/-- Art. 229c en 257: "Bij of krachtens algemene maatregel van bestuur kunnen". Een regel van art. 257 over alle belastingen moet in het
kader van § 4 passen en die aanvullen. -/
@[artikel "229c", artikel "257"]
def NadereRegel.toegestaan (r : NadereRegel) (bijOfKrachtensAmvb past : Bool) : Bool :=
  bijOfKrachtensAmvb && (r != .aanvullingHeffing || past)

/-- Art. 243: vrijstelling is verplicht als het volkenrecht ertoe noodzaakt, of het internationale gebruik naar het oordeel van beide
ministers. Over het volkenrecht hoeven de ministers niet te oordelen. -/
@[artikel "243"]
def art243_vrijstelling (volkenrechtNoodzaakt gebruikVolgensBzk gebruikVolgensFinancien : Bool) : Bool :=
  volkenrechtNoodzaakt || (gebruikVolgensBzk && gebruikVolgensFinancien)

/-- De voordelen die een verordening kan geven (art. 242 en 244). -/
@[artikel "244"]
inductive Tegemoetkoming where
  | vrijstelling | vermindering | ontheffing | teruggaaf
  deriving DecidableEq, Repr

/-- Art. 244: elk van de vier kan ambtshalve, maar alleen als de verordening haar kent. Alleen de heffingsambtenaar doet dit. -/
@[artikel "244"]
def art244_ambtshalve (door : Belastingambtenaar) (inVerordening : Tegemoetkoming → Bool) (t : Tegemoetkoming) : Bool :=
  door == .heffing && inVerordening t

end Wetgeving.Gemeentewet
