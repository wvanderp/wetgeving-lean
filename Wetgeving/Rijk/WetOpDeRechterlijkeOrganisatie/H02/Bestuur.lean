import Basis.Kalender
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Stemming
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Mandaat
import Wetgeving.Rijk.WetJustitieleEnStrafvorderlijkeGegevens.H02.VerklaringOmtrentGedrag

/-!
# Wet op de rechterlijke organisatie, art. 14–25 en 27–28: medewerkers, bestuur en vergadering van een gerecht

Bron: BWBR0001830, toestand van 1 juli 2025.
<https://wetten.overheid.nl/BWBR0001830/2025-07-01>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-! ## Wie bij een gerecht werkt (art. 14) -/

/-- Art. 14 lid 1–4: wie kan bij een rechtbank of gerechtshof griffierswerk doen? Buitengriffiers worden opgeroepen, de anderen schriftelijk
aangewezen. -/
@[artikel "14" 1, artikel "14" 2, artikel "14" 3, artikel "14" 4]
def kanGriffieren : Functionaris → Bool
  | .gerechtsambtenaar | .buitengriffier => true
  | .rechterlijk a => a == .rechterInOpleiding || a == .seniorGerechtsauditeur || a == .gerechtsauditeur
  | _ => false

/-- Een rechter is nooit griffier. -/
theorem griffier_geenRechter (a : Ambt) (h : kanGriffieren (.rechterlijk a) = true) : a.metRechtspraakBelast = false := by
  cases a <;> first | rfl | exact absurd h (by decide)

/-- Art. 14 lid 3: mag hij griffierswerk doen? De aanwijzing geldt ook voor andere gerechten. -/
@[artikel "14" 3, artikel "14" 4]
def griffierswerkBevoegd (f : Functionaris) (aangewezen schriftelijk : Bool) (_ander : Bool := false) : Bool :=
  kanGriffieren f && aangewezen && (f == .buitengriffier || schriftelijk)

/-- Art. 14 lid 7: aanwijzingen van de rechter of het deskundige lid binden wie hem met griffierswerk ondersteunt. -/
@[artikel "14" 7]
def art14_lid7_gebonden (f : Functionaris) (ondersteuntDezeRechterOfDitLid : Bool) : Bool := kanGriffieren f && ondersteuntDezeRechterOfDitLid

/-! ## Het bestuur (art. 15 en 16) -/

/-- De drie leden (art. 15 lid 1 en 2). -/
@[artikel "15" 1, artikel "15" 2, artikel "15" 3]
inductive Bestuursrol where
  /-- De voorzitter, met de titel van president. -/
  | president
  | anderRechterlijkLid
  | nietRechterlijkLid
  deriving DecidableEq, Repr

/-- Art. 15 lid 2: voldoet iemand aan de eis van zijn rol? `aanstelling`: hij vervult zijn rechtsprekende ambt op basis van een aanstelling (art. 5f lid 1
Wet rechtspositie rechterlijke ambtenaren), dus niet als oproepkracht. -/
@[artikel "15" 2]
def Bestuursrol.geschikt (r : Bestuursrol) (f : Functionaris) (aanstelling : Bool) : Bool :=
  match r, f with
  | .nietRechterlijkLid, .gerechtsambtenaar => true
  | .nietRechterlijkLid, _ => false
  | _, .rechterlijk a => a.metRechtspraakBelast && aanstelling
  | _, _ => false

vereist WetRechtspositieRechterlijkeAmbtenaren art "5f" lid 1 voor Bestuursrol.geschikt omdat "aanstelling als rechter"

/-- Functies die iemand naast zijn lidmaatschap kan hebben (art. 15 lid 7–9 en 84 lid 4 en 6). -/
@[artikel "15" 7, artikel "84" 6]
inductive Betrekking where
  | lidStatenGeneraal | minister | staatssecretaris
  /-- Vice-president of lid. -/
  | raadVanState
  /-- President of lid. -/
  | algemeneRekenkamer
  /-- Nationale ombudsman of substituut-ombudsman. -/
  | nationaleOmbudsman
  /-- Of ander beroep van rechtsbijstandverlener. -/
  | advocaatOfNotaris
  | ambtenaarMinisterie
  | lidRaadVoorDeRechtspraak
  | lidGerechtsbestuur
  | lidCollegeVanAfgevaardigden
  | rechterlijk (a : Ambt)
  deriving DecidableEq, Repr

def Betrekking.alle : List Betrekking :=
  [.lidStatenGeneraal, .minister, .staatssecretaris, .raadVanState, .algemeneRekenkamer, .nationaleOmbudsman, .advocaatOfNotaris,
    .ambtenaarMinisterie, .lidRaadVoorDeRechtspraak, .lidGerechtsbestuur, .lidCollegeVanAfgevaardigden] ++ Ambt.alle.map .rechterlijk

theorem Betrekking.mem_alle (b : Betrekking) : b ∈ Betrekking.alle := by
  cases b with
  | rechterlijk a => exact List.mem_append_right _ (List.mem_map_of_mem (Ambt.mem_alle a))
  | _ => exact List.mem_append_left _ (by decide)

/-- Art. 15 lid 7–9: wat een bestuurslid niet tevens mag zijn. Een plaats in een ander gerechtsbestuur regelt lid 6 (`tweedeBestuur`). -/
@[artikel "15" 7, artikel "15" 8, artikel "15" 9]
def Bestuursrol.onverenigbaar (r : Bestuursrol) : Betrekking → Bool
  | .lidGerechtsbestuur | .lidCollegeVanAfgevaardigden => false
  | .rechterlijk a => r == .nietRechterlijkLid || !(a.onderdeel == 2 || a.onderdeel == 3)
  | _ => true

/-- Art. 15 lid 6: kan een bestuurslid ook in het bestuur van een ander gerecht, de Centrale Raad van Beroep of het College van Beroep voor het
bedrijfsleven zitten? `andere`: van hoeveel andere besturen. -/
@[artikel "15" 6]
def Bestuursrol.tweedeBestuur (r : Bestuursrol) (tijdelijkeWaarneming bijzonderGeval : Bool) (andere : Nat) : Bool :=
  tijdelijkeWaarneming || (r == .nietRechterlijkLid && bijzonderGeval && andere == 1)

/-- **Een rechter zit nooit blijvend in twee besturen**, en een ander bestuurslid in hoogstens twee. Voor allebei kan het alleen tijdelijk, of voor de tweede in een bijzonder
geval. -/
theorem tweedeBestuur_grens (r : Bestuursrol) (b : Bool) (n : Nat) (h : r.tweedeBestuur false b n = true) : r = .nietRechterlijkLid ∧ b = true ∧ n = 1 := by
  simp only [Bestuursrol.tweedeBestuur, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Een benoeming als lid van een gerechtsbestuur of van de Raad (art. 15 lid 4 en 84 lid 3). -/
@[artikel "15" 4, artikel "84" 3]
structure Bestuursbenoeming where
  /-- Bij koninklijk besluit op voordracht van Onze Minister. -/
  koninklijkBesluit : Bool
  voordrachtMinister : Bool
  begin_ : Dag
  /-- `true`: de tweede benoeming, in hetzelfde gerecht. -/
  herbenoeming : Bool
  /-- De verklaring omtrent het gedrag (art. 28 Wet justitiële en strafvorderlijke gegevens) met de dag van afgifte. -/
  verklaringOmtrentGedrag : Option (WetJustitieleEnStrafvorderlijkeGegevens.Verklaring × Dag)
  deriving DecidableEq, Repr

/-- Art. 15 lid 4 en 84 lid 3: zes jaar, en bij herbenoeming drie; hier de dag waarop de periode voorbij is. -/
@[artikel "15" 4, artikel "84" 3]
def Bestuursbenoeming.einde (b : Bestuursbenoeming) : Dag := Kalender.jarenLater b.begin_ (if b.herbenoeming then 3 else 6)

/-- Art. 15 lid 5 en 84 lid 3: de verklaring is niet ouder dan drie maanden. Naar de letter geldt dat ook bij een herbenoeming: die is ook een benoeming. -/
@[artikel "15" 4, artikel "15" 5, artikel "84" 3]
def Bestuursbenoeming.geldig (b : Bestuursbenoeming) : Bool :=
  b.koninklijkBesluit && b.voordrachtMinister &&
    b.verklaringOmtrentGedrag.any fun (v, d) => WetJustitieleEnStrafvorderlijkeGegevens.art28_vog v && decide (d ≤ b.begin_) && decide (b.begin_ ≤ Kalender.maandenLater d 3)

/-- **Na negen jaar is het voorbij**: benoemd op 1 januari 2015 en herbenoemd, dan eindigt het lidmaatschap op 1 januari 2024. Bij een ander gerecht
kan een bestuurslid opnieuw beginnen. -/
theorem bestuursbenoeming_negenJaar : (Bestuursbenoeming.einde ⟨true, true, (Bestuursbenoeming.einde ⟨true, true, Datum.nr ⟨2015, 1, 1⟩, false, none⟩), true, none⟩) =
    Datum.nr ⟨2024, 1, 1⟩ := by decide +kernel

/-- Art. 15 lid 5: de aanbeveling van de Raad: het bestuur is gehoord en meldde de zienswijze van de ondernemingsraad. De aanbeveling bindt de
minister niet. -/
@[artikel "15" 5]
def art15_lid5_aanbevelingInOrde (bestuurGehoord zienswijzeOndernemingsraadGemeld : Bool) : Bool :=
  bestuurGehoord && zienswijzeOndernemingsraadGemeld

vereist WetOpDeOndernemingsraden voor art15_lid5_aanbevelingInOrde omdat "de zienswijze van de ondernemingsraad"

/-- Art. 15 lid 10, 86 lid 9 en 130 lid 5: kan de Staat met dit bestuurslid een arbeidsovereenkomst sluiten? Art. 3 onder a Ambtenarenwet 2017 verbiedt dat
voor leden van een orgaan of college. Deze bepalingen zetten dat verbod buiten toepassing voor wie geen rechter of officier is; voor rechterlijke ambtenaren
blijft het gelden (art. 3 onder b). -/
@[artikel "15" 10, artikel "86" 9, artikel "130" 5]
def arbeidsovereenkomstMogelijk (rechterlijkAmbtenaar : Bool) : Bool := !rechterlijkAmbtenaar

vereist Ambtenarenwet2017 art "3" voor arbeidsovereenkomstMogelijk omdat "met wie de overheid geen arbeidsovereenkomst sluit"

/-- Waarom een bestuurslid zijn plaats verliest (art. 16 lid 2–5, 38 en 86 lid 2–5). -/
@[artikel "16" 2, artikel "16" 3, artikel "16" 4, artikel "16" 5, artikel "86" 2, artikel "86" 3, artikel "86" 4, artikel "86" 5]
inductive Bestuursontslaggrond where
  | onverenigbareBetrekking
  /-- Ontslagen als rechter. `alleenAnderAmbt`: dat betreft alleen een rechtsprekend ambt zonder aanstelling, zoals dat van plaatsvervanger. -/
  | ontslagenAlsRechter (alleenAnderAmbt : Bool)
  | eigenVerzoek
  /-- Disciplinair, op voorstel van de Raad. -/
  | disciplinair
  /-- Art. 86 lid 2: een niet-rechterlijk lid van de Raad wordt rechter. -/
  | benoemdTotRechter
  deriving DecidableEq, Repr

/-- Art. 16 lid 2–5: moet ontslag als bestuurslid volgen? `some false`: het kan. -/
@[artikel "16" 2, artikel "16" 3, artikel "16" 4, artikel "16" 5]
def Bestuursrol.ontslag (r : Bestuursrol) : Bestuursontslaggrond → Option Bool
  | .onverenigbareBetrekking => some true
  | .ontslagenAlsRechter alleenAnder => if r == .nietRechterlijkLid || alleenAnder then none else some true
  | .eigenVerzoek => if r == .nietRechterlijkLid then none else some true
  | .disciplinair => if r == .nietRechterlijkLid then some false else none
  | .benoemdTotRechter => if r == .nietRechterlijkLid then some true else none

/-- **Voor ontslag op eigen verzoek van het niet-rechterlijke lid staat geen eigen regel.** Lid 5 noemt alleen dat hij "disciplinair gestraft, geschorst en
ontslagen" wordt bij koninklijk besluit; dat dekt een verzoek wel, maar een recht erop staat er niet, zoals lid 4 dat voor rechters geeft. -/
theorem ontslagOpVerzoek (r : Bestuursrol) : r.ontslag .eigenVerzoek = some true ↔ r ≠ .nietRechterlijkLid := by cases r <;> decide

/-- Art. 16 lid 1: de toelage na afloop: het verschil met het bestuurssalaris, drie jaar lang, na ten minste zes aaneengesloten jaren. Bedragen in
euro; is het gewone salaris hoger, dan is er geen verschil. -/
@[artikel "16" 1]
def art16_toelage (begin_ einde dag : Dag) (bestuurssalaris salaris : Nat) : Nat :=
  if Kalender.jarenLater begin_ 6 ≤ einde ∧ einde ≤ dag ∧ dag < Kalender.jarenLater einde 3 then bestuurssalaris - salaris else 0

/-- **De toelage vult precies aan**: wie zijn termijn uitdiende, houdt drie jaar ten minste het bestuurssalaris. -/
theorem toelage_vultAan (b e d s t : Nat) (h : Kalender.jarenLater b 6 ≤ e ∧ e ≤ d ∧ d < Kalender.jarenLater e 3) :
    s ≤ t + art16_toelage b e d s t := by
  simp only [art16_toelage, ite_eq_left h]
  omega

vereist WetRechtspositieRechterlijkeAmbtenaren art "7" voor art16_toelage omdat "het gewone salaris van een rechter"

/-- Wie over een kwestie rond een bestuurslid zelf beslist: het bestuur zonder dat lid (art. 16 lid 1, 25 lid 1 en 3 en 86 lid 6). -/
@[artikel "16" 1, artikel "25" 1, artikel "25" 3, artikel "86" 6]
def beslissersOver (leden : List Bestuursrol) (betrokkene : Bestuursrol) : List Bestuursrol := leden.filter (· != betrokkene)

/-- Niemand beslist over zijn eigen rechtspositie. -/
theorem nooitOverZichzelf (l : List Bestuursrol) (r : Bestuursrol) : r ∉ beslissersOver l r := by simp [beslissersOver]

vereist Ambtenarenwet2017 voor beslissersOver omdat "art. 25 lid 1: de bevoegdheden van de werkgever"

/-- Art. 25 lid 4 en 89 lid 2: voor gerechtsambtenaren en het bureau van de Raad geldt de laatst afgesloten cao voor het Rijk. -/
@[artikel "25" 4, artikel "89" 2]
def geldendeCao {C : Type} (afgesloten : List C) : Option C := afgesloten.getLast?

/-! ## Beslissen (art. 17 en 18) -/

/-- Art. 17 lid 1: ten minste de helft van de leden is er: van drie dus twee. -/
@[artikel "17" 1]
def art17_quorum (leden aanwezig : Nat) : Bool := decide (leden ≤ 2 * aanwezig)

/-- Art. 17: de beslissing van het bestuur; `none`: er is er geen. -/
@[artikel "17" 1, artikel "17" 2, artikel "17" 3]
def bestuursbeslissing (leden : Nat) (s : Stemming) : Option Bool := if art17_quorum leden s.aanwezig then s.uitslag else none

/-- Eén bestuurslid kan niets beslissen, ook de president niet. -/
example : bestuursbeslissing 3 ⟨1, 0, some true⟩ = none ∧ bestuursbeslissing 3 ⟨1, 1, some true⟩ = some true ∧
    bestuursbeslissing 3 ⟨1, 1, none⟩ = none := by decide

/-- **Met twee aanwezigen beslist de president alleen.** Bij verschil van mening geeft zijn stem de doorslag. -/
theorem president_beslist (s : Stemming) (h : s.aanwezig = 2) (b : Bool) (hv : s.voorzitter = some b) (k : s.klopt = true) :
    bestuursbeslissing 3 s = some b := by
  have q : art17_quorum 3 s.aanwezig = true := by rw [h]; decide
  simp only [bestuursbeslissing, q, ite_true]
  exact s.tweeAanwezig h b hv k

/-- Art. 31 lid 2 en 35 lid 6: het jaarplan en het jaarverslag vergen een meerderheid waar de president bij hoort. -/
@[artikel "31" 2, artikel "35" 6]
def planVastgesteld (leden : Nat) (s : Stemming) : Bool := art17_quorum leden s.aanwezig && s.meerderheidMetVoorzitter

/-- **Over het jaarplan heeft de president een veto.** Een gewone beslissing kunnen de twee anderen tegen hem doorzetten, het jaarplan, en dus de
begroting, niet. -/
theorem jaarplan_veto (n : Nat) (s : Stemming) (h : s.voorzitter = some false) : planVastgesteld n s = false := by
  simp [planVastgesteld, Stemming.meerderheidMetVoorzitter, h]

example : bestuursbeslissing 3 ⟨2, 1, some false⟩ = some true ∧ planVastgesteld 3 ⟨2, 1, some false⟩ = false := by decide

/-- Staken de stemmen, dan kan de president het jaarplan ook niet alleen vaststellen: lid 2 wijkt af van de gewone meerderheid, en 1 tegen 1 is geen
meerderheid. Naar de andere lezing blijft art. 17 lid 3 gelden, omdat art. 31 alleen van lid 2 afwijkt. -/
theorem jaarplan_staking (n : Nat) (s : Stemming) (h : s.voor = s.tegen) : planVastgesteld n s = false := by
  simp [planVastgesteld, Stemming.meerderheidMetVoorzitter, h]

/-- Wat het bestuur of de Raad aan een lid wil overlaten (art. 18 en 88). -/
@[artikel "18", artikel "88"]
structure Bestuursmachtiging where
  /-- De regels van art. 10:3 Awb gelden overeenkomstig. -/
  bevoegdheid : Awb.TeMandaterenBevoegdheid
  mandaat : Awb.Mandaat
  deriving DecidableEq, Repr

/-- Art. 18 en 88: afdeling 10.1.1 Awb geldt overeenkomstig. -/
@[artikel "18", artikel "88"]
def Bestuursmachtiging.geldig (m : Bestuursmachtiging) : Bool := Awb.art10_3_mandaatMogelijk m.bevoegdheid && m.mandaat.verleend

/-- **Het jaarplan kan niet aan de president alleen worden overgelaten.** De eis van art. 31 lid 2 is hier gelezen als een bijzondere
besluitvormingsprocedure (art. 10:3 lid 2 onder b Awb). -/
theorem jaarplan_nietInMandaat (m : Awb.Mandaat) : (Bestuursmachtiging.mk { versterkteMeerderheidOfProcedure := true } m).geldig = false := rfl

/-! ## Reglementen, vergadering en leiding (art. 19–25, 27 en 28) -/

/-- De vier reglementen van een gerecht (art. 19–21 en 23a lid 2). -/
@[artikel "19", artikel "20", artikel "21", artikel "23a" 2]
inductive Reglement where
  | huishoudelijk | bestuurs | zaaksverdeling
  /-- Van meer gerechten samen, als de Raad samenwerking heeft opgedragen. -/
  | gemeenschappelijk
  deriving DecidableEq, Repr

/-- Onderwerpen die een reglement moet of kan regelen. -/
@[artikel "19" 1, artikel "19" 2, artikel "20" 1, artikel "20" 2, artikel "21" 1, artikel "10" 4]
inductive Reglementsonderwerp where
  | werkwijzeEnTaakverdeling | machtiging | vervanging
  /-- Art. 19 lid 2: kwaliteit is het aandachtsgebied van een rechterlijk lid. -/
  | aandachtsgebiedKwaliteit
  | organisatiestructuur | indelingInKamers | toedelingVanZaken | uitvoeringKwaliteit | externeContacten | zetel
  /-- Per zittingsplaats, met het oog op een goede toegankelijkheid. -/
  | zakenPerZittingsplaats
  | samenwerking
  deriving DecidableEq, Repr

/-- Art. 19–21 en 23a: in welk reglement hoort een onderwerp? -/
@[artikel "19" 1, artikel "19" 2, artikel "20" 1, artikel "20" 2, artikel "21" 1, artikel "23a" 2]
def Reglementsonderwerp.hoortIn : Reglementsonderwerp → Reglement
  | .werkwijzeEnTaakverdeling | .machtiging | .vervanging | .aandachtsgebiedKwaliteit => .huishoudelijk
  | .organisatiestructuur | .indelingInKamers | .toedelingVanZaken | .uitvoeringKwaliteit | .externeContacten | .zetel => .bestuurs
  | .zakenPerZittingsplaats => .zaaksverdeling
  | .samenwerking => .gemeenschappelijk

/-- Art. 21a lid 3: het bestuurs- en het zaaksverdelingsreglement komen in de Staatscourant. -/
@[artikel "21a" 3, artikel "23a" 2]
def Reglement.inStaatscourant : Reglement → Bool
  | .bestuurs | .zaaksverdeling => true
  | .huishoudelijk | .gemeenschappelijk => false

/-- **Wie machtiging heeft gekregen, is niet openbaar, wie welke zaak krijgt wel.** -/
theorem openbaarheid_reglementen : (Reglementsonderwerp.hoortIn .machtiging).inStaatscourant = false ∧
    (Reglementsonderwerp.hoortIn .toedelingVanZaken).inStaatscourant = true := by decide

/-- Art. 19 lid 2: wie kwaliteit in zijn portefeuille krijgt. -/
@[artikel "19" 2]
def art19_lid2_kwaliteit (r : Bestuursrol) : Bool := r != .nietRechterlijkLid

/-- Art. 21 lid 2 en 3: wie vooraf een zienswijze over de strafzaken in het zaaksverdelingsreglement mag geven. -/
@[artikel "21" 2, artikel "21" 3]
def zienswijzeZaaksverdeling : Gerecht → Option Ambt
  | .rechtbank => some .hoofdofficier
  | .gerechtshof => some .landelijkHoofdadvocaatGeneraal
  | .hogeRaad => none

/-- Hoe iemand aan de gerechtsvergadering meedoet (art. 22). -/
@[artikel "22" 1, artikel "22" 3]
inductive Deelname where
  | lid | opUitnodiging | geen
  deriving DecidableEq, Repr

/-- Art. 22 lid 1 en 3: wie bij het gerecht werkt en vergadert. `aanwijzing`: een plaatsvervanger met een aanwijzing volgens art. 5f lid 3 Wet rechtspositie
rechterlijke ambtenaren. `tevensPlaatsvervanger`: een gerechtsauditeur die ook rechter-plaatsvervanger is. -/
@[artikel "22" 1, artikel "22" 3]
def deelnameVergadering (f : Functionaris) (aanwijzing tevensPlaatsvervanger : Bool) : Deelname :=
  match f with
  | .rechterlijk .rechterPlaatsvervanger | .rechterlijk .raadsheerPlaatsvervanger => if aanwijzing then .lid else .opUitnodiging
  | .rechterlijk .gerechtsauditeur | .rechterlijk .seniorGerechtsauditeur => if tevensPlaatsvervanger then .lid else .opUitnodiging
  | .rechterlijk a => if a == .rechterInOpleiding || a.metRechtspraakBelast then .lid else .geen
  | .gerechtsambtenaar => .opUitnodiging
  | _ => .geen

vereist WetRechtspositieRechterlijkeAmbtenaren art "5f" lid 3 voor deelnameVergadering omdat "de aanwijzing van een plaatsvervanger"

/-- **Een rechter in opleiding is lid, een ervaren rechter-plaatsvervanger mag alleen op uitnodiging komen**, en het niet-rechterlijke bestuurslid,
een gerechtsambtenaar, ook. -/
theorem vergadering_plaatsvervanger : deelnameVergadering (.rechterlijk .rechterInOpleiding) false false = .lid ∧
    deelnameVergadering (.rechterlijk .rechterPlaatsvervanger) false false = .opUitnodiging ∧
    deelnameVergadering .gerechtsambtenaar false false = .opUitnodiging := by decide

/-- Art. 22 lid 2 en 27: de president zit de vergadering voor en vertegenwoordigt het gerecht. -/
@[artikel "22" 2, artikel "27"]
def voorzitterEnVertegenwoordiger : Bestuursrol := .president

/-- De taken van het bestuur (art. 23 lid 1 en 3). -/
@[artikel "23" 1, artikel "23" 3]
inductive Bestuurstaak where
  | automatisering                    -- lid 1 onder a
  | begroting                         -- b
  | huisvestingEnBeveiliging          -- c
  | kwaliteitWerkwijze                -- d
  | personeel                         -- e
  | overigeMaterieleVoorzieningen     -- f
  /-- Lid 3: juridische kwaliteit en uniforme rechtstoepassing. -/
  | juridischeKwaliteit
  deriving DecidableEq, Repr

/-- Art. 23a lid 1: welke taken gerechten op last van de Raad samen moeten uitvoeren. -/
@[artikel "23a" 1]
def Bestuurstaak.samenwerkingOpTeDragen : Bestuurstaak → Bool
  | .begroting | .juridischeKwaliteit => false
  | _ => true

/-- Art. 23 lid 3 en 28: over juridische kwaliteit overlegt het bestuur met de gerechtsvergadering of een afvaardiging, en die kan het daarover adviseren. -/
@[artikel "23" 3, artikel "28"]
def Bestuurstaak.overlegVergadering (t : Bestuurstaak) : Bool := t == .juridischeKwaliteit

/-- Art. 24 lid 1: voor welke taken het bestuur aan alle ambtenaren van het gerecht, ook rechters, aanwijzingen kan geven. -/
@[artikel "24" 1]
def Bestuurstaak.aanwijzingMogelijk (t : Bestuurstaak) : Bool := t != .juridischeKwaliteit

/-- **Juridische kwaliteit wordt besproken, niet bevolen.** Zij is ook de enige taak die de Raad niet mag laten bundelen, naast de begroting. -/
theorem kwaliteit_overleg (t : Bestuurstaak) : t.overlegVergadering = !t.aanwijzingMogelijk := by cases t <;> rfl

/-- Art. 23 lid 4: bestuursleden geven elkaar wat zij voor deze taken nodig hebben. -/
@[artikel "23" 4]
def art23_lid4_inlichtingen (noodzakelijkVoorTaak : Bool) : Bool := noodzakelijkVoorTaak

end Wetgeving.WetOpDeRechterlijkeOrganisatie
