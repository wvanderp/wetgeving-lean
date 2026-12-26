import Wetgeving.Rijk.Gemeentewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.Provinciewet.H08.AlgemeneBepalingen

/-!
# Provinciewet, hoofdstuk VIII: voorzien bij taakverwaarlozing (art. 120–121f)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Bij een gemeente grijpt meestal de provincie in, en soms de minister. Bij een provincie is er maar één toezichthouder: de minister wie het aangaat.
-/

namespace Wetgeving.Provinciewet

open Gemeentewet (Art108_Bevoegdheid)

/-- Art. 120: laat een bestuurscommissie een gevorderde beslissing liggen, dan voorzien provinciale staten of gedeputeerde staten, wie de bevoegdheden overdroeg. -/
@[artikel "120" 1, artikel "120" 2]
def art120_voorziet (overgedragenDoor : Insteller) (b : Art108_Bevoegdheid) (nietOfNietNaarBehoren : Bool) : Option Insteller :=
  match b with
  | .medebewind => if nietOfNietNaarBehoren then some overgedragenDoor else none
  | .autonomie => none

/-- Bij een eigen taak van de provincie voorziet niemand in de plaats van de commissie, en zolang zij haar werk doet ook niet. -/
theorem art120_alleenMedebewind (i : Insteller) (n : Bool) : art120_voorziet i .autonomie n = none ∧ art120_voorziet i .medebewind true = some i ∧ art120_voorziet i .medebewind false = none := ⟨rfl, rfl, rfl⟩

/-- Art. 121 lid 1–3 en 121b: mag de minister het besluit tot indeplaatsstelling op deze dag uitvoeren? Alleen bij medebewind dat uitblijft, na de termijn van lid 2 of bij spoed, en niet als het provinciebestuur alsnog
voorzag of het besluit is ingetrokken. -/
@[artikel "121" 1, artikel "121" 2, artikel "121b"]
def art121_magUitvoeren (i : Gemeentewet.Indeplaatsstelling) (dag : Dag) : Bool :=
  (i.verwaarlozing.inGebreke && i.verwaarlozing.bevoegdheid == .medebewind) && (decide (i.termijn < dag) || i.spoed) && !(i.alsnogVoorzien.any (· ≤ dag) || i.ingetrokken.any (· ≤ dag))

/-- Elke voorwaarde telt. **In de eigen huishouding kan de minister de provincie nooit vervangen**, ook niet bij spoed. -/
theorem art121_elkeVoorwaarde (g : Bool) : let i (b : Art108_Bevoegdheid) : Gemeentewet.Indeplaatsstelling := { verwaarlozing := ⟨b, g⟩, termijn := 10 }
    art121_magUitvoeren (i .medebewind) 11 = g ∧ art121_magUitvoeren (i .medebewind) 10 = false ∧ art121_magUitvoeren { i .medebewind with spoed := true } 1 = g ∧
    art121_magUitvoeren { i .autonomie with spoed := true } 11 = false ∧ art121_magUitvoeren { i .medebewind with alsnogVoorzien := some 9 } 11 = false ∧ art121_magUitvoeren { i .medebewind with ingetrokken := some 9 } 11 = false := by
  cases g <;> decide

/-- Art. 121 lid 3: bij een resultaat dat te laat dreigt te komen, noemt het besluit per onderdeel een termijn. De minister neemt over wat niet op tijd af is. `onderdelen`: termijn en dag waarop het klaar was. -/
@[artikel "121" 3]
def art121_lid3_overgenomen (onderdelen : List (Dag × Option Dag)) (dag : Dag) : List Nat :=
  (List.range onderdelen.length).filter fun i => onderdelen[i]?.any fun (termijn, klaar) => decide (termijn < dag) && !klaar.any (· ≤ termijn)

/-- Art. 121 lid 4: het besluit en het voornemen staan in de Staatscourant, met een afschrift aan de minister van BZK én aan provinciale staten. -/
@[artikel "121" 4]
def art121_lid4_medegedeeld (inStaatscourant afschriftBzk afschriftStaten : Bool) : Bool := inStaatscourant && afschriftBzk && afschriftStaten

/-- **Een bericht in het provinciaal blad is niet genoeg**: het Rijk gebruikt zijn eigen blad, zoals ook wanneer de minister bij een gemeente ingrijpt. -/
theorem art121_lid4_elkeEis (s b p : Bool) : (art121_lid4_medegedeeld s b p = true ↔ s = true ∧ b = true ∧ p = true) ∧ Gemeentewet.Toezichthouder.minister.blad = .staatscourant := by
  cases s <;> cases b <;> cases p <;> decide

/-- Art. 121 lid 5: gaan samenhangende zaken bij dezelfde provincie meer ministers aan, dan kunnen zij hun bevoegdheid aan een van hen overdragen. -/
@[artikel "121" 5]
def art121_lid5_eenMinister (aantalMinisters : Nat) (zelfdeProvincie samenhang : Bool) : Bool := decide (2 ≤ aantalMinisters) && zelfdeProvincie && samenhang

/-- Art. 121a lid 1: de minister heeft bij de uitvoering de bevoegdheden van het verwaarlozende orgaan, niet meer. -/
@[artikel "121a" 1]
def art121a_bevoegdheden {B : Type} (vanOrgaan : B → Bool) (b : B) : Bool := vanOrgaan b

/-- Art. 121a lid 1, slot, "in afwijking van artikel 176": wie de provincie bij de uitvoering in rechte vertegenwoordigt: zo nodig de minister, anders de commissaris. -/
@[artikel "121a" 1]
def art121a_vertegenwoordigerIsMinister (tijdensUitvoering nodig : Bool) : Bool := tijdensUitvoering && nodig

/-- Art. 121 lid 1 en 121a lid 2: de kosten voor de provincie, na aftrek van wat zij bij derden kan verhalen, zo nodig bij dwangbevel. -/
@[artikel "121" 1, artikel "121a" 2]
def art121a_lastenProvincie (kosten verhaalbaarBijDerden : Nat) : Nat := kosten - verhaalbaarBijDerden

/-- Meer ministers, dezelfde provincie en samenhang zijn alle drie nodig. De minister treedt alleen op waar het nodig is, met de macht van wie hij vervangt en op kosten van de provincie. -/
theorem art121a_minister {B : Type} (f : B → Bool) (x : B) (a b : Bool) (k : Nat) : art121_lid5_eenMinister 2 a b = (a && b) ∧ art121_lid5_eenMinister 1 true true = false ∧ art121a_bevoegdheden f x = f x ∧
    art121a_vertegenwoordigerIsMinister a b = (a && b) ∧ art121a_lastenProvincie k 0 = k ∧ art121a_lastenProvincie k k = 0 := by simp [art121_lid5_eenMinister, art121a_bevoegdheden, art121a_vertegenwoordigerIsMinister, art121a_lastenProvincie]

/-- Art. 121b: de minister kan het besluit intrekken als voldoende aannemelijk is dat het provinciebestuur zonder voorbehoud zal voorzien. -/
@[artikel "121b"]
def art121b_magIntrekken (aannemelijk zonderVoorbehoud : Bool) : Bool := zonderVoorbehoud && aannemelijk

/-- Art. 121c en 121e lid 2: wat door de minister aangewezen ambtenaren mogen: art. 5:15 tot en met 5:17 Awb, met inachtneming van art. 5:12 en 5:13. Interpretatiekeuze, als bij de gemeente: art. 5:16a hoort erbij. -/
@[artikel "121c", artikel "121e" 2]
def toezichtambtenaarBevoegd (aangewezen redelijkerwijsNodig : Bool) : Awb.Toezichtbevoegdheid → Bool
  | .plaatsBetreden | .inlichtingenVorderen | .identiteitsbewijsVorderen | .zakelijkeGegevensInzien => aangewezen && redelijkerwijsNodig
  | .zakenOnderzoeken | .vervoermiddelOnderzoeken => false

/-- Wie bezwaar behandelt of verweerder is. -/
@[artikel "121d" 1, artikel "121d" 2]
inductive Wederpartij where
  | minister
  | provinciebestuur
  deriving DecidableEq, Repr

/-- Art. 121d lid 1 en 2: tegen een besluit dat de minister namens de provincie nam, gaat bezwaar naar de minister, die ook in beroep de verweerder is. -/
@[artikel "121d" 1, artikel "121d" 2]
def art121d_wederpartij (genomenDoorMinister : Bool) : Wederpartij := if genomenDoorMinister then .minister else .provinciebestuur

/-- Art. 121d lid 3: het provinciebestuur kan tegen zo'n besluit niet in beroep. Over het besluit tot indeplaatsstelling zelf zegt dit lid niets. -/
@[artikel "121d" 3]
def art121d_lid3_beroepProvinciebestuur (tegenBesluitNamensOrgaan : Bool) : Bool := !tegenBesluitNamensOrgaan

/-- **Een burger die door het besluit van de minister wordt geraakt, moet bij de minister zijn; de provincie zelf kan er niets tegen doen.** -/
theorem art121d_rechtsgang : art121d_wederpartij true = .minister ∧ art121d_wederpartij false = .provinciebestuur ∧ art121d_lid3_beroepProvinciebestuur true = false ∧ art121d_lid3_beroepProvinciebestuur false = true := by decide

/-- Art. 121e lid 1 en 2: wat de minister bij de uitvoering van het provinciebestuur kan verlangen: aanwijzingen opvolgen, ambtenaren en informatie op eerste vordering, en faciliteiten. -/
@[artikel "121e" 1, artikel "121e" 2]
def art121e_kanVerlangen : Gemeentewet.Medewerking → Bool
  | .aanwijzingOpvolgen | .ambtenarenLeveren | .informatieGeven | .faciliteiten => true

/-- **Tegenover een provincie staat de minister sterker dan tegenover een gemeente.** Daar kan hij volgens art. 124g Gemeentewet geen ambtenaren en informatie op eerste vordering krijgen. -/
theorem art121e_sterker (m : Gemeentewet.Medewerking) : art121e_kanVerlangen m = true ∧ (Gemeentewet.Toezichthouder.minister.kanVerlangen m = false ↔ m = .ambtenarenLeveren ∨ m = .informatieGeven) := by cases m <;> decide

/-- Art. 121f: regels over systematische informatie voor het toezicht: bij AMvB op voordracht van de minister van BZK; nadere regels over de toepassing ook bij ministeriële regeling. -/
@[artikel "121f"]
def art121f_grondslag (nadereRegels : Bool) : Gemeentewet.Informatiegrondslag → Bool
  | .amvb => true
  | .ministerieleRegeling => nadereRegels
  | .wet | .provincialeVerordening => false

/-- Een ministeriële regeling kan de plicht niet zelf in het leven roepen; een provinciale verordening ook niet, anders dan bij gemeenten. -/
theorem art121f_grondslagen (n : Bool) : art121f_grondslag n .amvb = true ∧ art121f_grondslag false .ministerieleRegeling = false ∧ art121f_grondslag true .ministerieleRegeling = true ∧
    art121f_grondslag n .provincialeVerordening = false := by cases n <;> decide

end Wetgeving.Provinciewet
