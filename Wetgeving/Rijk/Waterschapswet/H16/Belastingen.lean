import Wetgeving.Rijk.Gemeentewet.H15.AndereBelastingen
import Wetgeving.Rijk.Gemeentewet.H15.Verordening
import Wetgeving.Rijk.Waterschapswet.H10.AlgemeenBestuur

/-!
# Waterschapswet, hoofdstuk XVI: de waterschapsbelastingen (art. 110–115a)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Art. 112 is vervallen.
-/

namespace Wetgeving.Waterschapswet

/-- Art. 110: alleen het algemeen bestuur voert een belasting in, wijzigt haar of schaft haar af, en alleen bij belastingverordening. -/
@[artikel "110"]
def art110_geldig (door : Orgaan) (bijBelastingverordening : Bool) : Bool := bijBelastingverordening && door == .algemeenBestuur

/-- Het dagelijks bestuur kan geen belasting invoeren, ook niet na een overdracht: art. 83 lid 2 onder d verbiedt die. En erover besluiten kan niet achter gesloten deuren (art. 36). -/
theorem art110_alleenAlgemeenBestuur (o : Orgaan) (v : Bool) : (art110_geldig o v = true ↔ o = .algemeenBestuur ∧ v = true) ∧ BevoegdheidAB.heffen.overdraagbaar false = false := by cases o <;> cases v <;> decide

/-- Art. 111: wat in de belastingverordening ontbreekt van wat in dit geval nodig is. Een einde van de heffing noemt het artikel niet; het tijdstip van inwerkingtreding moet er altijd in staan. -/
@[artikel "111"]
def art111_ontbreekt (nodig vermeld : List Gemeentewet.Verordeningselement) (inwerkingtredingVermeld : Bool) : List String :=
  ((nodig.filter fun e => e != .beeindiging && !vermeld.contains e).map reprStr) ++ if inwerkingtredingVermeld then [] else ["inwerkingtreding"]

/-- Een verordening zonder tarief is onvolledig; een zonder einddatum niet. -/
theorem art111_voorbeelden : (art111_ontbreekt [.belastingplichtige, .tarief] [.belastingplichtige] true).length = 1 ∧ art111_ontbreekt [.tarief, .beeindiging] [.tarief] true = [] ∧ art111_ontbreekt [] [] false = ["inwerkingtreding"] := by decide

/-! ## Art. 113: het gesloten stelsel -/

/-- De belastingen die art. 113 noemt. -/
@[artikel "113"]
inductive Waterschapsbelasting where
  /-- Art. 114. -/
  | precario
  /-- Art. 115. -/
  | rechten
  /-- Art. 117. -/
  | watersysteemheffing
  /-- Art. 122a. -/
  | wegenheffing
  /-- Art. 122d. -/
  | zuiveringsheffing
  deriving DecidableEq, Repr

/-- Art. 113: mag deze belasting worden geheven? Een van de vijf (`some b`), of een die op een bijzondere wet berust, zoals de verontreinigingsheffing voor lozen op oppervlaktewater. -/
@[artikel "113"]
def art113_magHeffen (uitDezeWet : Option Waterschapsbelasting) (krachtensBijzondereWet : Bool) : Bool := uitDezeWet.isSome || krachtensBijzondereWet

vereist Waterwet art "7.2" lid 2 voor art113_magHeffen omdat "de verontreinigingsheffing van het waterschap"

/-- Uit welke belasting een taak wordt betaald (art. 117, 122a en 122d); `none`: geen eigen heffing. -/
@[artikel "117" 1, artikel "122a" 1, artikel "122d" 1]
def Taak.heffing : Taak → Option Waterschapsbelasting
  | .watersysteembeheer | .muskusEnBeverratten => some .watersysteemheffing
  | .zuivering | .zuiveringAnderSysteem => some .zuiveringsheffing
  | .wegenbeheer => some .wegenheffing
  | .andere => none

/-- **Elke kerntaak heeft haar eigen belasting, en de rattenvanger wordt uit de watersysteemheffing betaald.** Een eigen belasting bedenken kan een waterschap niet; voor een andere waterstaatstaak, zoals vaarwegen, wijst de wet geen heffing aan. -/
theorem heffing_perTaak (t : Taak) (b : Waterschapsbelasting) (k : Bool) : (t.kerntaak = true → t.heffing.isSome = true) ∧ (t.heffing = none ↔ t = .andere) ∧ Taak.muskusEnBeverratten.heffing = Taak.watersysteembeheer.heffing ∧ Taak.wegenbeheer.heffing = some .wegenheffing ∧
    art113_magHeffen (some b) k = true ∧ art113_magHeffen none k = k := by cases t <;> cases b <;> cases k <;> decide

/-! ## Art. 114: precariobelasting -/

/-- Art. 114: precariobelasting voor voorwerpen onder, op of boven grond of water van het waterschap voor de openbare dienst, niet voor netten voor drinkwater, energie of warmte. -/
@[artikel "114" 1, artikel "114" 2]
def art114_belastbaar (grondOfWaterOpenbareDienst : Bool) : Option Gemeentewet.VrijgesteldNet → Bool
  | none => grondOfWaterOpenbareDienst
  | some .drinkwater | some .energie | some .warmte => false

vereist Drinkwaterwet art "7" lid 1 voor art114_belastbaar omdat "onder a: infrastructuur voor drinkwater"
vereist Energiewet art "1.1" voor art114_belastbaar omdat "onder b: transmissie- en distributiesysteembeheerder"
vereist Warmtewet art "38" voor art114_belastbaar omdat "onder c: werken voor warmte"

/-- **Een steiger boven een sloot van het waterschap is te belasten, een waterleiding eronder niet.** De vrijstellingen zijn die van de Gemeentewet. -/
theorem art114_netten (g : Bool) (n : Option Gemeentewet.VrijgesteldNet) : art114_belastbaar g none = g ∧ art114_belastbaar g n = Gemeentewet.art228_belastbaar g n := by rcases n with _ | n <;> cases g <;> first | decide | (cases n <;> decide)

/-! ## Art. 115 en 115a: rechten, en kleine aanslagen -/

/-- Waarvoor het waterschap rechten kan heffen (art. 115 lid 1). -/
@[artikel "115" 1]
inductive Recht where
  /-- a: gebruik van bezittingen, werken of inrichtingen volgens hun bestemming. -/
  | gebruikBezittingen
  /-- b: het genot van diensten. -/
  | genotDiensten
  /-- c: verzoeken om vergunning of ontheffing behandelen. -/
  | vergunningaanvraag
  /-- d: op verzoek van een glastuinbouwbedrijf gewasbeschermingsmiddelen uit zijn afvalwater verwijderen. -/
  | gewasbeschermingsmiddelen
  deriving DecidableEq, Repr

/-- Art. 115 lid 1: kan het recht worden geheven? Het is een gesloten lijst ("alleen"); onderdeel d alleen op verzoek van een glastuinbouwbedrijf. -/
@[artikel "115" 1]
def Recht.kanHeffen (r : Recht) (opVerzoekGlastuinbouwbedrijf : Bool) : Bool := r != .gewasbeschermingsmiddelen || opVerzoekGlastuinbouwbedrijf

/-- Art. 115 lid 2: voor hoofdstuk XVI en XVIII zijn rechten waterschapsbelastingen. -/
@[artikel "115" 2]
def art115_lid2_rechtIsBelasting (hoofdstuk : String) : Bool := ["XVI", "XVIII"].contains hoofdstuk

/-- Art. 115 lid 1 onder d: hoe de tekst het afvalwater omschrijft: "afvalwater als bedoeld in artikel 3.4 van de Waterwet". -/
@[artikel "115" 1]
def art115_afvalwaterVolgens : String × String := ("Waterwet", "3.4")

/-- Wat in hoofdstuk 3 van de Waterwet nog geldt: alleen de bepalingen over de deltacommissaris. -/
def waterwetHoofdstuk3 : List String := ["3.6a", "3.6b", "3.6c", "3.6d", "3.6e"]

/-- **De retributie voor glastuinders verwijst naar een vervallen artikel.** Art. 3.4 Waterwet is op 1 januari 2024 opgegaan in art. 2.17 Omgevingswet. Elders in deze wet is die verwijzing wel vervangen (art. 1 en 122c). -/
theorem art115_vervallenWaterwet : waterwetHoofdstuk3.contains art115_afvalwaterVolgens.2 = false ∧ Taak.zuivering.volgensOmgevingswet = some .zuivering := by decide

/-- Eén post in een verordening met rechten (art. 115 lid 3). -/
@[artikel "115" 3]
structure Rechtenraming where
  geraamdeBaten : Nat
  geraamdeLasten : Nat
  deriving DecidableEq, Repr

/-- Art. 115 lid 3: de geraamde baten in de verordening gaan niet uit boven de geraamde lasten. Interpretatiekeuze, als bij de Gemeentewet: geteld over de hele verordening. Dat btw en vervanging als last tellen, zoals daar, staat er niet bij. -/
@[artikel "115" 3]
def art115_lid3_toegestaan (posten : List Rechtenraming) : Bool := decide ((posten.map (·.geraamdeBaten)).sum ≤ (posten.map (·.geraamdeLasten)).sum)

/-- Kostendekkend mag, winst niet; een dure vergunning mag een goedkope meebetalen. Buiten hoofdstuk XVI en XVIII telt een recht niet als belasting. -/
theorem rechten_grenzen (r : Recht) (v : Bool) : art115_lid3_toegestaan [⟨100, 100⟩] = true ∧ art115_lid3_toegestaan [⟨101, 100⟩] = false ∧ art115_lid3_toegestaan [⟨150, 100⟩, ⟨40, 90⟩] = true ∧ (r.kanHeffen v = false ↔ r = .gewasbeschermingsmiddelen ∧ v = false) ∧
    ["XVI", "XVII", "XVIIb", "XVIII"].map art115_lid2_rechtIsBelasting = [true, false, false, true] := by cases r <;> cases v <;> decide

/-- Art. 115a: wordt de aanslag opgelegd? Niet als het totaal van het aanslagbiljet niet boven het bedrag uit de verordening uitgaat. `drempel`: `none` als de verordening er geen noemt. In centen. -/
@[artikel "115a" 1, artikel "115a" 2]
def art115a_opleggen (aanslagenOpBiljet : List Nat) (drempel : Option Nat) : Bool := drempel.all (· < aanslagenOpBiljet.sum)

/-- **Drie aanslagen van vier euro op één biljet blijven niet liggen bij een drempel van tien euro**, een losse wel. -/
theorem art115a_samen (l : List Nat) : art115a_opleggen [400, 400, 400] (some 1000) = true ∧ art115a_opleggen [400] (some 1000) = false ∧ art115a_opleggen [1000] (some 1000) = false ∧ art115a_opleggen l none = true := ⟨by decide, by decide, by decide, rfl⟩

end Wetgeving.Waterschapswet
