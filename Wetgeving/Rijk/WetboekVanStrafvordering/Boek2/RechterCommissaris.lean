import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Opsporing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Voorarrest

/-!
# Wetboek van Strafvordering, Boek 2, titel II en III: de rechter-commissaris (art. 170–209 en 227–241c)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Het verhoor van getuigen (art. 210–226s) staat in `Boek2/Getuigen.lean`, het DNA-onderzoek in `Boek2/DnaOnderzoek.lean`.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Titel II: taak en werkwijze -/

/-- Wie de rechter-commissaris in beweging brengt (art. 170 lid 2). -/
@[artikel "170" 2]
inductive Aanzet where
  | ambtshalve | vorderingOfficier | verzoekVerdachte
  deriving DecidableEq, Repr

/-- Art. 170: ambtshalve alleen in door de wet bepaalde gevallen; verder op vordering of verzoek (ook van de raadsman, art. 241b). -/
@[artikel "170" 1, artikel "170" 2, artikel "241b"]
def Aanzet.mogelijk (wetNoemtAmbtshalve : Bool) : Aanzet → Bool
  | .ambtshalve => wetNoemtAmbtshalve
  | _ => true

/-- Art. 171: de griffier staat hem bij; alleen in dringende gevallen kan een ander, na beëdiging, voor bepaalde verrichtingen griffier zijn. -/
@[artikel "171" 1, artikel "171" 2]
def art171_griffier (griffier dringend beedigd : Bool) : Bool := griffier || (dringend && beedigd)

/-- Het proces-verbaal van een verhoor (art. 172–175). -/
@[artikel "172", artikel "173", artikel "174", artikel "175"]
structure VerhoorProcesverbaal where
  /-- Art. 173: geen vragen die een onvrije verklaring uitlokken. -/
  inVrijheid : Bool := true
  /-- Art. 172 lid 2 en 3: gewenste vragen en eigen woorden zijn opgenomen. -/
  wensenOpgenomen : Bool := true
  /-- Art. 174: ondertekend na voorlezing en volharding, of de reden waarom niet is vermeld. -/
  ondertekendOfReden : Bool := true
  /-- Art. 175 lid 4: ondertekend door rechter-commissaris en griffier. -/
  rechterEnGriffier : Bool := true
  deriving DecidableEq, Repr

@[artikel "172" 1, artikel "172" 2, artikel "172" 3, artikel "173", artikel "174" 1, artikel "174" 2, artikel "175" 4]
def VerhoorProcesverbaal.inOrde (p : VerhoorProcesverbaal) : Bool :=
  p.inVrijheid && p.wensenOpgenomen && p.ondertekendOfReden && p.rechterEnGriffier

/-- Art. 175 lid 1–3: tussengeschreven tekst en niet gewaarmerkte doorhalingen zijn van onwaarde; de rest blijft geldig. -/
@[artikel "175" 1, artikel "175" 2, artikel "175" 3]
def art175_geldig (tussenDeRegels doorhaling gewaarmerktOfReden : Bool) : Bool := !tussenDeRegels && (!doorhaling || gewaarmerktOfReden)

/-- Art. 176 en 227 lid 1: deskundigen benoemen, ambtshalve, op vordering of op verzoek; een verzoek van de verdachte geldt als een verzoek van
art. 182, zodat bezwaar bij de rechtbank openstaat. -/
@[artikel "176", artikel "227" 1]
def art176_benoemen (_ : Aanzet) (belangOnderzoek : Bool) : Bool := belangOnderzoek

/-- Art. 177 en 177a: hij kan opdrachten geven aan politie, marechaussee, bijzondere diensten en boa's, zo veel mogelijk via de officier, en aan de
reclassering. De officier zorgt dat hij tijdig alle stukken krijgt. -/
@[artikel "177" 1, artikel "177" 2, artikel "177a"]
def art177_opdracht (functie : Art141_Functie) (boa : Bool) : Bool :=
  boa || (art141_opsporingsambtenaar functie && functie != .officierVanJustitie)

/-- Art. 178: een strafbaar feit tijdens het onderzoek zonder officier: proces-verbaal, en eventueel ambtshalve bewaring in de gevallen en op de
gronden van art. 67 en 67a. Dit is de enige bewaring zonder vordering (vergelijk `art63_bewaring`). -/
@[artikel "178"]
def art178_bewaring (h : Hechtenisafweging) (officierAfwezig tijdensOnderzoek : Bool) : Bool :=
  officierAfwezig && tijdensOnderzoek && h.toegestaan .bewaring

/-- Art. 178a: werken buiten het eigen gebied: zelf, na bericht aan de ambtgenoot, of bij dringende noodzaak door overdracht. Voor afgeschermde
getuigen (art. 226m–226s) is alleen de rechter-commissaris in Rotterdam bevoegd. -/
@[artikel "178a" 1, artikel "178a" 2, artikel "178a" 3, artikel "178a" 4]
def art178a_bevoegd (afgeschermdeGetuige rotterdam eigenGebied ambtgenootBericht : Bool) : Bool :=
  if afgeschermdeGetuige then rotterdam else eigenGebied || ambtgenootBericht

/-- Art. 179: blijkt hij onbevoegd, dan blijft het gedane onderzoek geldig. -/
@[artikel "179"]
def art179_blijftGeldig (_onbevoegdGebleken : Bool) : Bool := true

/-- Art. 180: waken tegen vertraging: op verzoek, of ambtshalve als hij al onderzoek doet. Hij kan een termijn stellen of de zaak voorleggen aan de
rechtbank, die haar met art. 29f kan beëindigen. -/
@[artikel "180" 1, artikel "180" 2, artikel "180" 3]
def art180_beoordelen (a : Aanzet) (verrichtOnderzoek : Bool) : Bool :=
  match a with | .verzoekVerdachte => true | .ambtshalve => verrichtOnderzoek | .vorderingOfficier => false

/-! ## Titel III: aanleiding tot onderzoek -/

/-- Een aanleiding voor onderzoekshandelingen (art. 181–183). -/
@[artikel "181" 1, artikel "182" 1, artikel "182" 7, artikel "183" 1]
inductive Onderzoeksaanleiding where
  /-- Art. 181: vordering van de officier. -/
  | vordering
  /-- Art. 182: verzoek van wie als verdachte is verhoord of al wordt vervolgd. -/
  | verzoek (verhoordOfVervolgd : Bool)
  /-- Art. 182 lid 7: ambtshalve, voor het feit van de voorlopige hechtenis. -/
  | ambtshalve (voorlopigeHechtenis : Bool)
  /-- Art. 183: wens van de verdachte binnen een onderzoek van art. 181 of 182 lid 7. -/
  | wens (onderzoekLoopt : Bool)
  deriving DecidableEq, Repr

/-- Art. 181–183: is dit een geldige aanleiding? -/
@[artikel "181" 1, artikel "182" 1, artikel "182" 2, artikel "182" 3, artikel "182" 7, artikel "183" 1]
def Onderzoeksaanleiding.mogelijk : Onderzoeksaanleiding → Bool
  | .vordering => true
  | .verzoek ok | .ambtshalve ok | .wens ok => ok

/-- Art. 181 lid 2, 182 lid 4–6 en 183 lid 2–3: bezwaar tegen een weigering bij de rechtbank, binnen veertien dagen: alleen voor de verdachte. De wet
zegt hier niet vanaf wanneer; hier vanaf de dag van de beschikking. -/
@[artikel "181" 2, artikel "182" 4, artikel "182" 5, artikel "182" 6, artikel "183" 2, artikel "183" 3]
def Onderzoeksaanleiding.bezwaarTot (a : Onderzoeksaanleiding) (weigering : Dag) : Option Dag :=
  match a with
  | .verzoek _ | .wens _ => some (uitersteDag weigering 14)
  | _ => none

/-- Wie nog niet als verdachte is verhoord en niet wordt vervolgd, kan zelf geen onderzoek vragen, ook al weet hij dat hij verdacht wordt. -/
theorem art182_nietVerhoord : (Onderzoeksaanleiding.verzoek false).mogelijk = false := rfl

/-- Art. 181 lid 3 en 184: de verdachte krijgt vordering, beslissing en inlichtingen, tenzij het onderzoek zich verzet; de officier levert het
dossier. -/
@[artikel "181" 3, artikel "184" 1, artikel "184" 2]
def art181_aanVerdachte (bekend onderzoekVerzet : Bool) : Bool := bekend && !onderzoekVerzet

/-! ## Verhoren en schouw -/

/-- Art. 185: een regiebijeenkomst, met eventueel een termijn voor vorderingen en verzoeken. De wet verbindt geen gevolg aan het verstrijken. -/
@[artikel "185" 1, artikel "185" 2]
def art185_regiebijeenkomst (noodzakelijk : Bool) : Bool := noodzakelijk

/-- Wie een verhoor wil bijwonen (art. 186, 186a en 187). -/
@[artikel "186" 1, artikel "186a" 1, artikel "186a" 2]
inductive Bijwoner where
  | officier | raadsman | verdachte
  deriving DecidableEq, Repr

/-- De omstandigheden van een verhoor door de rechter-commissaris. -/
@[artikel "187" 1, artikel "187" 2]
structure Getuigenverhoor where
  belangVerbiedt : Bool := false
  /-- Art. 186a lid 2: de rechter-commissaris vindt aanwezigheid van de verdachte wenselijk. -/
  verdachteWenselijk : Bool := false
  /-- Art. 187 lid 1: de getuige kan waarschijnlijk niet op de zitting verschijnen, en uitstel is mogelijk. -/
  nietOpZitting : Bool := false
  /-- Art. 187 lid 2: verdachte en raadsman worden geweerd om een belang van art. 187d. -/
  geweerd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 186 lid 1, 186a lid 1–2 en 187: mag deze persoon erbij zijn? Worden verdachte en raadsman geweerd, dan ook de officier. Vragen opgeven kan
altijd (art. 186 lid 3, 186a lid 3); het onderzoek wacht op niemand (art. 186 lid 2). -/
@[artikel "186" 1, artikel "186" 2, artikel "186" 3, artikel "186a" 1, artikel "186a" 2, artikel "186a" 3, artikel "187" 1, artikel "187" 2]
def Bijwoner.toegelaten (v : Getuigenverhoor) (b : Bijwoner) : Bool :=
  !v.geweerd && match b with
    | .officier => true
    | .raadsman => !v.belangVerbiedt
    | .verdachte => v.verdachteWenselijk || v.nietOpZitting

/-- **Gelijke wapens als de verdediging wordt geweerd.** Dan staat ook de officier buiten. Bij een gewoon verbod in het belang van het onderzoek geldt
dat niet: dan zit de officier er wel en de raadsman niet. -/
theorem art187_gelijkeWapens (v : Getuigenverhoor) (h : v.geweerd = true) (b : Bijwoner) : b.toegelaten v = false := by
  simp [Bijwoner.toegelaten, h]

theorem art186a_ongelijk : Bijwoner.officier.toegelaten { belangVerbiedt := true } = true ∧
    Bijwoner.raadsman.toegelaten { belangVerbiedt := true } = false := by decide

/-- Art. 187 lid 3 en 187a: wie niet aanwezig was, hoort zo spoedig mogelijk wat is verklaard; heeft de verdachte geen raadsman, dan wordt er een
aangewezen. -/
@[artikel "187" 3, artikel "187a"]
def art187a_aanwijzen (heeftRaadsman raadsmanZouMogenBijwonen : Bool) : Bool := !heeftRaadsman && raadsmanZouMogenBijwonen

/-- Art. 187b en 187c: een vraag beletten kan, met melding in het proces-verbaal; anderen kunnen bijzondere toegang krijgen. -/
@[artikel "187b" 1, artikel "187b" 2, artikel "187c"]
def art187b_melden (vraagBelet : Bool) : Bool := vraagBelet

/-- Art. 187d: een antwoord geheimhouden voor officier, verdachte en raadsman, met de reden in het proces-verbaal en de melding dat de vraag is
beantwoord. Er is geen beroep (lid 5). -/
@[artikel "187d" 1, artikel "187d" 2, artikel "187d" 3, artikel "187d" 4, artikel "187d" 5]
def art187d_geheim (belang : Option Afschermingsbelang) (redenVermeld meldingBeantwoord : Bool) : Bool :=
  belang.isSome && redenVermeld && meldingBeantwoord

/-- Art. 188 en 189: getuigen worden apart gehouden en apart verhoord, tenzij de rechter-commissaris hen tegenover elkaar stelt. -/
@[artikel "188", artikel "189" 1, artikel "189" 2]
def art189_samen (bevelConfrontatie : Bool) : Bool := bevelConfrontatie

/-- Art. 190: wordt naar naam en verwantschap gevraagd? Niet bij een bedreigde getuige of een afgeschermde getuige met verborgen identiteit; bij
verwachte overlast kan het achterwege blijven, met de reden in het proces-verbaal. -/
@[artikel "190" 1, artikel "190" 2, artikel "190" 3, artikel "190" 4, artikel "190" 5, artikel "190" 6]
def art190_identiteitVragen (bedreigd afgeschermdVerborgen overlastBepaald : Bool) : Bool :=
  !bedreigd && !afgeschermdVerborgen && !overlastBepaald

/-- Art. 191: een tolk bij onvoldoende Nederlands ("kan"), en hulp of schriftelijke vragen bij een beperking in horen of spreken ("bepaalt"). Een niet
beëdigde tolk wordt eerst beëdigd. -/
@[artikel "191" 1, artikel "191" 2, artikel "191" 3]
def art191_hulpVerplicht (_beheerstNederlandsOnvoldoende kanNietHorenOfSpreken : Bool) : Bool := kanNietHorenOfSpreken

/-- **Voor wie geen Nederlands spreekt is een tolk bij de rechter-commissaris geen plicht naar de letter van art. 191.** Voor de verdachte volgt het
recht op een tolk uit art. 27 lid 4; voor de getuige staat het nergens. -/
theorem art191_taalNietVerplicht : art191_hulpVerplicht true false = false ∧ art27_lid4_tolk true false = true := by decide

/-- Art. 192 en 193: schouw door de rechter-commissaris, met bericht aan de officier en, als het onderzoek dat toelaat, aan de verdachte. Is een woning
tegen de wil betreden, dan volgt een proces-verbaal binnen twee keer vierentwintig uur. -/
@[artikel "192" 1, artikel "192" 2, artikel "192" 3, artikel "193" 1, artikel "193" 2]
def art192_procesverbaalOpTijd (minuten : Nat) : Bool := decide (minuten ≤ etmaal 2)

/-- Art. 195: onderzoek aan of in het lichaam op bevel van de rechter-commissaris. In het lichaam alleen bij de verdachte met ernstige bezwaren en door
een arts; aan lichaam of kleding bij dringende noodzaak ook bij een ander die vermoedelijk sporen draagt. -/
@[artikel "195" 1, artikel "195" 2, artikel "195" 3, artikel "195" 4, artikel "195" 5]
def art195_onderzoek (inLichaam verdachte ernstigeBezwaren dringendMetSporen arts medischBezwaar gehoord beslotenPlaats : Bool) : Bool :=
  gehoord && beslotenPlaats && if inLichaam then verdachte && ernstigeBezwaren && arts && !medischBezwaar
    else (verdachte && ernstigeBezwaren) || dringendMetSporen

/-! ## Observatie in een instelling (art. 196–198) -/

/-- Een bevel tot overbrenging ter observatie. -/
@[artikel "196", artikel "197" 1]
structure Observatie where
  /-- Art. 196: er is voorlopige hechtenis bevolen. -/
  voorlopigeHechtenis : Bool
  noodzakelijkEnNietAnders : Bool
  /-- Art. 197 lid 1: het oordeel van een deskundige, en de verdachte is gehoord of opgeroepen. -/
  deskundigeOordeel : Bool
  gehoordOfOpgeroepen : Bool
  dagen : Nat
  verlenging : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 196–198: is het bevel toegestaan? Zeven weken, eenmaal met hoogstens zeven weken te verlengen. -/
@[artikel "196", artikel "197" 1, artikel "198" 1, artikel "198" 2, artikel "198" 3]
def Observatie.toegestaan (o : Observatie) : Bool :=
  o.voorlopigeHechtenis && o.noodzakelijkEnNietAnders && o.deskundigeOordeel && o.gehoordOfOpgeroepen && decide (o.dagen ≤ weken 7) &&
    decide (o.verlenging ≤ weken 7)

/-- **Een observatie van veertien weken past niet binnen de voorlopige hechtenis vóór de zitting.** Het verblijf telt als voorlopige hechtenis (art. 198
lid 1): zeven weken plus zeven is 98 dagen, en gevangenhouding duurt hoogstens negentig. De volle verlenging kan dus alleen als zij al tijdens de
bewaring begint of doorloopt nadat de zitting is begonnen. -/
theorem art198_langerDanGevangenhouding : art66_maximum < weken 7 + weken 7 ∧ weken 7 + weken 7 ≤ art64_maximum + art66_maximum := by decide

/-- Art. 197 lid 2–4: het bevel en de afwijzing van een eigen verzoek worden betekend; de verdachte kan binnen drie dagen in beroep bij de
rechtbank. -/
@[artikel "197" 2, artikel "197" 3, artikel "197" 4]
def art197_beroepTot (betekening : Dag) : Dag := uitersteDag betekening 3

/-- Art. 198 lid 1, 4 en 5: het verblijf eindigt als de verdachte vrij moet of als de rechter-commissaris dat beveelt; de minister wijst de instellingen
aan. -/
@[artikel "198" 1, artikel "198" 4, artikel "198" 5]
def art198_eindigt (moetVrij bevelEinde : Bool) : Bool := moetVrij || bevelEinde

/-- Art. 199: vormverzuimen laat hij zo mogelijk herstellen, met aanwijzing van wat opnieuw moet. -/
@[artikel "199"]
def art199_herstellen (verzuim herstelMogelijk : Bool) : Bool := verzuim && herstelMogelijk

/-! ## Het verhoor van de verdachte (art. 200–209) -/

/-- Art. 200 en 205: de verdachte in vrijheid kan worden gedagvaard; verschijnt hij niet, dan opnieuw, met een bevel tot medebrenging. -/
@[artikel "200", artikel "205"]
def art205_medebrenging (gedagvaard verschenen inVrijheid : Bool) : Bool := gedagvaard && !verschenen && inVrijheid

/-- Art. 202, 203, 204, 211 en 212: een verhinderde verdachte of getuige wordt bezocht, en in Aruba, Curaçao, Sint Maarten of Caribisch Nederland door de
rechter daar gehoord; dat proces-verbaal komt gesloten en verzegeld. -/
@[artikel "202" 1, artikel "202" 2, artikel "203", artikel "204", artikel "211", artikel "212" 1, artikel "212" 2]
inductive Verhoorplaats where
  | bijRechterCommissaris | waarHijVerblijft | doorRechterOverzee
  deriving DecidableEq, Repr

@[artikel "202" 1, artikel "203", artikel "211", artikel "212" 1]
def verhoorplaats (verhinderd overzee : Bool) : Verhoorplaats :=
  if overzee then .doorRechterOverzee else if verhinderd then .waarHijVerblijft else .bijRechterCommissaris

/-- Art. 206 en 214: een medegebrachte verdachte of getuige kan hoogstens vierentwintig uur worden vastgehouden, als het onderzoek dat dringend vergt; het
bevel vermeldt de redenen. -/
@[artikel "206" 1, artikel "206" 2, artikel "214" 1, artikel "214" 2]
def art206_verzekering (medegebracht dringendNoodzakelijk redenenVermeld : Bool) (minuten : Nat) : Bool :=
  medegebracht && dringendNoodzakelijk && redenenVermeld && decide (minuten ≤ etmaal 1)

/-- Art. 209: de verdachte hoort wat getuigen buiten zijn aanwezigheid zeiden; wordt iets onthouden, dan hoort hij dát. -/
@[artikel "209"]
def art209_meedelen (onderzoekVerbiedt : Bool) : String := if onderzoekVerbiedt then "dat iets wordt onthouden" else "de verklaring"

/-! ## Deskundigen en beëindiging (art. 227–241c) -/

/-- Art. 227 lid 2: beveelt de verdachte deskundigen aan, dan komt er een van hen in het onderzoek, tenzij het onderzoek zich verzet. -/
@[artikel "227" 2]
def art227_keuzeVerdachte (aanbevolen onderzoekVerzet : Bool) : Bool := aanbevolen && !onderzoekVerzet

/-- Art. 228 lid 1–3 en 230 lid 1: officier en verdachte horen van de benoeming, de opdracht en het rapport; de kennisgeving kan in het belang van het
onderzoek worden uitgesteld. -/
@[artikel "228" 1, artikel "228" 2, artikel "228" 3, artikel "230" 1]
def art228_kennisgevenNu (onderzoekVerzet : Bool) : Bool := !onderzoekVerzet

/-- Art. 228 lid 4 en 230 lid 2: de eigen deskundige van de verdachte: binnen een week na de dagtekening opgegeven kan hij meekijken; na het rapport kan
er een het verslag onderzoeken, zonder termijn. -/
@[artikel "228" 4, artikel "230" 2]
def art228_opgaveTot (dagtekening : Dag) : Dag := uitersteDag dagtekening 7

/-- Art. 229, 231, 232 en 236: toelichting op de opdracht (met bericht aan partijen, uit te stellen), nader onderzoek door dezelfde of een andere
deskundige, verhoor, en eventueel geheimhouding. -/
@[artikel "229" 1, artikel "229" 2, artikel "231" 1, artikel "231" 2, artikel "232", artikel "236"]
def art231_nieuweDeskundigeKrijgtVerslag (andereDeskundige : Bool) : Bool := andereDeskundige

/-- Waarom het onderzoek eindigt (art. 237 en 238). -/
@[artikel "237", artikel "238" 1, artikel "238" 2]
inductive OnderzoekseindeRC where
  | voltooid | geenGrondVoortzetting
  /-- Art. 238 lid 1: de officier ziet af van verdere vervolging. -/
  | officierZietAf
  /-- Art. 238 lid 2: de officier wil dagvaarden. -/
  | voornemenDagvaarden
  deriving DecidableEq, Repr

/-- Moet de rechter-commissaris stoppen? Alleen bij een voorgenomen dagvaarding kan hij doorgaan; dan staat in het dossier dat het onderzoek nog
loopt. -/
@[artikel "237", artikel "238" 1, artikel "238" 2]
def OnderzoekseindeRC.verplicht (e : OnderzoekseindeRC) : Bool := e != .voornemenDagvaarden

/-- Art. 241c: tegen de rechtbank die in beroep een vordering van deze titel afwijst, heeft het openbaar ministerie geen cassatie. -/
@[artikel "241c"]
def art241c_cassatieOM (inHogerBeroep vorderingNietToegewezen : Bool) : Bool := !(inHogerBeroep && vorderingNietToegewezen)

end Wetgeving.WetboekVanStrafvordering
