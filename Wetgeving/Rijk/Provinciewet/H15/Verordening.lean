import Wetgeving.Rijk.Gemeentewet.H15.AndereBelastingen
import Wetgeving.Rijk.Gemeentewet.H15.Verordening
import Wetgeving.Rijk.Provinciewet.H09.Staten

/-!
# Provinciewet, hoofdstuk XV: belastingverordening, gesloten stelsel, precario en rechten (art. 220–221, 222c–226, 229a, 229b en 232h)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De opcenten op de motorrijtuigenbelasting staan in `H15/Opcenten.lean`. Art. 222b is vervallen.
-/

namespace Wetgeving.Provinciewet

/-- Art. 220: alleen provinciale staten voeren een belasting in, wijzigen haar of schaffen haar af, en alleen bij belastingverordening. -/
@[artikel "220"]
def art220_geldig (door : Orgaan) (bijBelastingverordening : Bool) : Bool := bijBelastingverordening && door == .staten

/-- Gedeputeerde staten kunnen geen belasting invoeren, ook niet na een overdracht: art. 152 lid 2 onder g verbiedt die. -/
theorem art220_alleenStaten (o : Orgaan) (v : Bool) : (art220_geldig o v = true ↔ o = .staten ∧ v = true) ∧ (Statenbevoegdheid.genoemd "220").overdraagbaar false = false := by cases o <;> cases v <;> decide

/-- Art. 220a: wat in de belastingverordening ontbreekt van wat in dit geval nodig is. -/
@[artikel "220a"]
def art220a_ontbreekt (nodig vermeld : List Gemeentewet.Verordeningselement) : List Gemeentewet.Verordeningselement := nodig.filter fun e => !vermeld.contains e

/-! ## Art. 221: het gesloten stelsel -/

/-- De belastingen van § 2. **Het zijn er drie, waar de Gemeentewet er twaalf kent.** -/
@[artikel "221" 1, artikel "222", artikel "222c", artikel "223"]
inductive ProvincialeBelasting where
  /-- Art. 222: opcenten op de motorrijtuigenbelasting. -/
  | opcenten
  /-- Art. 222c. -/
  | precario
  /-- Art. 223. -/
  | rechten
  deriving DecidableEq, Repr

/-- Alle belastingen van § 2. -/
@[artikel "221" 1]
def ProvincialeBelasting.alle : List ProvincialeBelasting := [.opcenten, .precario, .rechten]

/-- Art. 221 lid 1: mag deze belasting worden geheven? Alleen een van § 2 (`some b`), of een die op een andere wet berust. -/
@[artikel "221" 1]
def art221_lid1_magHeffen (uitDitHoofdstuk : Option ProvincialeBelasting) (krachtensAndereWet : Bool) : Bool := krachtensAndereWet || uitDitHoofdstuk.isSome

/-- Art. 221 lid 2: de verordening kiest de maatstaf, maar het bedrag hangt niet af van inkomen, winst of vermogen. `eigenRegel`: § 2 of een andere wet schrijft een maatstaf voor, zoals bij de opcenten. Interpretatiekeuze, als bij de
Gemeentewet: het verbod blijft ook dan staan. -/
@[artikel "221" 2]
def art221_lid2_toegestaan (eigenRegel volgtEigenRegel : Bool) : Gemeentewet.Heffingsmaatstaf → Bool
  | .inkomen | .winst | .vermogen => false
  | .andere => volgtEigenRegel || !eigenRegel

/-! ## Art. 222c: precariobelasting -/

/-- Art. 222c: precariobelasting voor voorwerpen onder, op of boven provinciegrond voor de openbare dienst, niet voor netten voor drinkwater, energie of warmte. -/
@[artikel "222c" 1, artikel "222c" 2]
def art222c_belastbaar (provinciegrondOpenbareDienst : Bool) : Option Gemeentewet.VrijgesteldNet → Bool
  | none => provinciegrondOpenbareDienst
  | some .drinkwater | some .energie | some .warmte => false

vereist Drinkwaterwet art "7" lid 1 voor art222c_belastbaar omdat "onder a: infrastructuur voor drinkwater"
vereist Energiewet art "1.1" voor art222c_belastbaar omdat "onder b: transmissie- en distributiesysteembeheerder"
vereist Warmtewet art "38" voor art222c_belastbaar omdat "onder c: werken voor warmte"

/-! ## Art. 223–226: rechten -/

/-- Waarvoor de provincie rechten kan heffen (art. 223 lid 1). -/
@[artikel "223" 1]
inductive Recht where
  /-- a: gebruik van provinciale bezittingen, werken of inrichtingen volgens hun bestemming. -/
  | gebruikBezittingen
  /-- b: het genot van diensten van het provinciebestuur. -/
  | genotDiensten
  deriving DecidableEq, Repr

/-- Het recht als recht van de gemeente. Vermakelijkheden (art. 229 lid 1 onder c Gemeentewet) belast de provincie niet. -/
@[artikel "223" 1]
def Recht.alsGemeente : Recht → Gemeentewet.Recht
  | .gebruikBezittingen => .gebruikBezittingen
  | .genotDiensten => .genotDiensten

/-- Art. 223 lid 1 en 224: kan het recht worden geheven? Ook als het feit zich buiten de provincie voordoet. -/
@[artikel "223" 1, artikel "224"]
def Recht.kanHeffen (_ : Recht) (toegestaanOfVerleendDoorProvincie _binnenProvincie : Bool) : Bool := toegestaanOfVerleendDoorProvincie

/-- Art. 223 lid 2: voor heel hoofdstuk XV zijn rechten provinciale belastingen; bij de gemeente niet voor § 2. -/
@[artikel "223" 2]
def art223_lid2_rechtIsBelasting (paragraaf : Nat) : Bool := [1, 2, 3].contains paragraaf

/-- **Een vergunning is belastbaar waar de aanvrager ook woont, en voor feesten vraagt de provincie niets.** -/
theorem rechten_naastGemeentewet (r : Recht) (v b : Bool) : r.kanHeffen v b = v ∧ r.alsGemeente.kanHeffen false false b = true ∧ r.alsGemeente ≠ .vermakelijkheden ∧ art223_lid2_rechtIsBelasting 2 = true ∧ Gemeentewet.art229_lid3_rechtIsBelasting 2 = false := by
  cases r <;> cases v <;> cases b <;> decide

/-- De ramingen voor de rechten in een verordening (art. 225). -/
@[artikel "225" 1, artikel "225" 2]
structure Rechtenraming where
  geraamdeBaten : Nat
  geraamdeLasten : Nat
  /-- Lid 2 onder a: bijdragen aan bestemmingsreserves en voorzieningen voor noodzakelijke vervanging. -/
  vervanging : Nat := 0
  /-- Lid 2 onder b: btw die recht geeft op een bijdrage uit het compensatiefonds. -/
  btw : Nat := 0
  deriving DecidableEq, Repr

vereist WetOpHetBTWCompensatiefonds art "3" voor Rechtenraming omdat "lid 2 onder b: btw met recht op een bijdrage telt als last"

/-- Art. 225: de geraamde baten in de verordening gaan niet uit boven de lasten, met vervanging en btw erbij. Interpretatiekeuze, als bij de Gemeentewet: geteld over de hele verordening. -/
@[artikel "225" 1, artikel "225" 2]
def art225_toegestaan (posten : List Rechtenraming) : Bool :=
  decide ((posten.map (·.geraamdeBaten)).sum ≤ (posten.map fun p => p.geraamdeLasten + p.vervanging + p.btw).sum)

/-- Kostendekkend mag, winst niet; een dure vergunning mag een goedkope meebetalen. Vervanging en btw tellen elk mee. -/
theorem art225_kostendekkend : art225_toegestaan [⟨100, 100, 0, 0⟩] = true ∧ art225_toegestaan [⟨101, 100, 0, 0⟩] = false ∧ art225_toegestaan [⟨130, 100, 10, 20⟩] = true ∧ art225_toegestaan [⟨131, 100, 10, 20⟩] = false ∧
    art225_toegestaan [⟨150, 100, 0, 0⟩, ⟨40, 90, 0, 0⟩] = true := by decide

/-- Art. 226 en 232h: waarover bij of krachtens AMvB nadere regels kunnen komen. -/
@[artikel "226", artikel "232h"]
inductive NadereRegel where
  /-- Art. 226: over de belastingen van § 2. -/
  | belastingZelf
  /-- Art. 232h: ter aanvulling van § 3, over heffing en invordering. -/
  | aanvullingHeffing
  deriving DecidableEq, Repr

/-- Art. 226 en 232h: mag de nadere regel? Een aanvulling op § 3 moet in het kader van die paragraaf passen. -/
@[artikel "226", artikel "232h"]
def NadereRegel.toegestaan (r : NadereRegel) (bijOfKrachtensAmvb past : Bool) : Bool := bijOfKrachtensAmvb && (past || r == .belastingZelf)

/-- De regering kan de invordering aanvullen, maar niet omgooien. -/
theorem nadereRegel_past (b p : Bool) : NadereRegel.aanvullingHeffing.toegestaan b p = (b && p) ∧ NadereRegel.belastingZelf.toegestaan b p = b := by cases b <;> cases p <;> decide

/-! ## Art. 229a en 229b: vrijstelling -/

/-- Art. 229a: vrijstelling is verplicht als het volkenrecht ertoe noodzaakt, of het internationale gebruik naar het oordeel van de ministers van BZK en Financiën samen. -/
@[artikel "229a"]
def art229a_vrijstelling (volkenrechtNoodzaakt gebruikVolgensBzk gebruikVolgensFinancien : Bool) : Bool := (gebruikVolgensFinancien && gebruikVolgensBzk) || volkenrechtNoodzaakt

/-- Art. 229b: een vrijstelling, vermindering, ontheffing of teruggaaf uit de verordening kan de heffingsambtenaar ook ambtshalve geven. -/
@[artikel "229b"]
def art229b_ambtshalve (doorHeffingsambtenaar inVerordening : Bool) (_ : Gemeentewet.Tegemoetkoming) : Bool := doorHeffingsambtenaar && inVerordening

end Wetgeving.Provinciewet
