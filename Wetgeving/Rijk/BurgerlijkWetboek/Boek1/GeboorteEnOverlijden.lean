import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# Burgerlijk Wetboek Boek 1, titel 4, afdeling 4: akten van geboorte en overlijden, attestatie de vita (art. 1:19–1:19k)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>
-/

namespace Wetgeving.BurgerlijkWetboek

open AlgemeneTermijnenwet (einddag)

/-- Waar een geboorte of overlijden plaatsvond. -/
@[artikel "1:19" 1, artikel "1:19" 2, artikel "1:19a" 1, artikel "1:19a" 2, artikel "1:19f" 1, artikel "1:19f" 2, artikel "1:19g" 1, artikel "1:19g" 2]
inductive Aktelocatie where
  | gemeente (naam : String)
  /-- Onderweg binnen Nederland: de gemeente waar het kind of het lijk het voertuig verlaat of het schip aanlegt. -/
  | onderwegInNederland (verlaatIn : String)
  /-- Zeereis of internationale vlucht met een in Nederland geregistreerd vaartuig of luchtvaartuig. -/
  | zeeOfInternationaleVlucht
  /-- Plaats onbekend: waar het kind is aangetroffen of het lijk is gevonden of aan land gebracht. -/
  | onbekend (gevondenIn : String)
  /-- Alleen bij overlijden: op een installatie op zee, lijk in Nederland aan land gebracht (art. 1:19f lid 3). -/
  | installatieOpZee (aanLandIn : String)
  deriving DecidableEq, Repr

/-- Art. 1:19, 1:19a, 1:19f en 1:19g: de gemeente waarvan de ambtenaar de akte opmaakt. Bij een onbekende plaats en onderweg geldt die gemeente ook
als geboorteplaats of plaats van overlijden. -/
@[artikel "1:19" 1, artikel "1:19" 2, artikel "1:19a" 1, artikel "1:19a" 2, artikel "1:19f" 1, artikel "1:19f" 2, artikel "1:19f" 3, artikel "1:19g" 1, artikel "1:19g" 2]
def Aktelocatie.gemeenteVanAkte : Aktelocatie → String
  | .gemeente n | .onderwegInNederland n | .onbekend n | .installatieOpZee n => n
  | .zeeOfInternationaleVlucht => "'s-Gravenhage"

/-- Art. 1:19a lid 2 en 1:19g lid 2: de gezagvoerder schrijft binnen vierentwintig uur een voorlopige akte in het journaal, met twee getuigen (bij een
geboorte zo mogelijk met de vader). -/
@[artikel "1:19a" 2, artikel "1:19g" 2]
def art1_19a_voorlopigeAkteGeldig (urenNaGebeurtenis getuigen : Nat) : Bool := decide (urenNaGebeurtenis ≤ 24) && decide (2 ≤ getuigen)

/-- Art. 1:19b en 1:19e lid 12: is een aanwijzing van het openbaar ministerie nodig? Dat is zo als plaats, dag of naam van de moeder onbekend is, of
als een gevraagde verklaring van arts of verloskundige uitblijft. -/
@[artikel "1:19b", artikel "1:19e" 11, artikel "1:19e" 12]
def art1_19b_bevelNodig (plaatsBekend dagBekend moederBekend : Bool) (verklaringGevraagdEnUitgebleven : Bool) : Bool :=
  !plaatsBekend || !dagBekend || !moederBekend || verklaringGevraagdEnUitgebleven

/-- Art. 1:19c: een voorlopige naam (art. 1:5 lid 10) gaat onverwijld naar de minister. -/
@[artikel "1:19c"]
def art1_19c_afschriftMinister (voorlopigeNaam : Bool) : Bool := voorlopigeNaam

/-! ## Geslacht (art. 1:19d) -/

/-- De vermelding van het geslacht in de geboorteakte. -/
@[artikel "1:19d" 1, artikel "1:19d" 3]
inductive Geslachtsvermelding where
  | man
  | vrouw
  /-- "dat het geslacht van het kind niet is kunnen worden vastgesteld" -/
  | nietVastgesteld
  deriving DecidableEq, Repr

/-- Art. 1:19d lid 2 en 3: na hoogstens drie maanden komt er een nieuwe akte. Zij volgt de medische verklaring; zonder verklaring, of als die niets
vaststelt, blijft het geslacht open. -/
@[artikel "1:19d" 1, artikel "1:19d" 2, artikel "1:19d" 3]
def art1_19d_nieuweAkte (medischeVerklaring : Option Geslachtsvermelding) : Geslachtsvermelding := medischeVerklaring.getD .nietVastgesteld

/-- Lid 2: de uiterste dag van de nieuwe akte; bij eerder overlijden is dat bij die aangifte. -/
@[artikel "1:19d" 2]
def art1_19d_uiterlijk (geboren : Dag) (aangifteOverlijden : Option Dag) : Option Dag :=
  (einddag geboren (.maanden 3)).map fun e => match aangifteOverlijden with | some o => min o e | none => e

/-- **De open vermelding is geen tussenstand maar een mogelijke eindstand**: zonder medische verklaring blijft zij staan. -/
theorem art1_19d_blijvend : art1_19d_nieuweAkte none = .nietVastgesteld := rfl

/-! ## Aangifte van geboorte (art. 1:19e) -/

/-- Wie aangifte kan doen. -/
@[artikel "1:19e" 2, artikel "1:19e" 3, artikel "1:19e" 4, artikel "1:19e" 6]
inductive Geboorteaangever where
  | barendeMoeder
  /-- De vader, of de moeder die het kind niet heeft gebaard. -/
  | andereOuder
  | aanwezigeBijGeboorte
  /-- De bewoner van het huis, of het hoofd van de inrichting of zijn schriftelijk aangewezen ondergeschikte. -/
  | bewonerOfHoofd
  /-- Door of vanwege de burgemeester. -/
  | burgemeester
  deriving DecidableEq, Repr

/-- Wie er is en aangifte kan doen. -/
structure Aangeversituatie where
  andereOuderKan : Bool
  aanwezigeKan : Bool
  bewonerOfHoofdKan : Bool
  deriving DecidableEq, Repr

/-- Art. 1:19e lid 3–6: wie aangifte moet doen: de andere ouder, dan wie erbij was, dan de bewoner of het hoofd, en ten slotte de burgemeester. -/
@[artikel "1:19e" 3, artikel "1:19e" 4, artikel "1:19e" 5, artikel "1:19e" 6]
def art1_19e_verplicht (s : Aangeversituatie) : Geboorteaangever :=
  if s.andereOuderKan then .andereOuder else if s.aanwezigeKan then .aanwezigeBijGeboorte
  else if s.bewonerOfHoofdKan then .bewonerOfHoofd else .burgemeester

/-- **De vrouw die is bevallen mag aangifte doen, maar hoeft nooit.** -/
theorem art1_19e_moederNooitVerplicht (s : Aangeversituatie) : art1_19e_verplicht s ≠ .barendeMoeder := by
  unfold art1_19e_verplicht; split <;> (try split) <;> (try split) <;> decide

/-- Art. 1:19e lid 1, 2, 10 en 13: elektronisch kunnen alleen de ouders aangifte doen, als die weg open is, met de burgerservicenummers en een
bevestiging van arts of verloskundige. In persoon kan iedereen uit lid 2–6. -/
@[artikel "1:19e" 1, artikel "1:19e" 2, artikel "1:19e" 10, artikel "1:19e" 13]
def art1_19e_aangifteKan (a : Geboorteaangever) (elektronisch : Bool) (wegOpen bsnOpgegeven bevestigdDoorArts : Bool := false) : Bool :=
  !elektronisch || ((a == .barendeMoeder || a == .andereOuder) && wegOpen && bsnOpgegeven && bevestigdDoorArts)

/-- Art. 1:19e lid 7: de laatste dag voor de aangifte: "binnen drie dagen na de dag der bevalling", met de Algemene termijnenwet. -/
@[artikel "1:19e" 7]
def art1_19e_uiterlijk (bevalling : Dag) : Option Dag := einddag bevalling (.dagen 3)

/-- Een aangifte te laat? Dan krijgt het openbaar ministerie bericht. -/
@[artikel "1:19e" 7]
def art1_19e_meldenAanOM (bevalling aangifte : Dag) : Bool := (art1_19e_uiterlijk bevalling).any fun e => decide (e < aangifte)

/-- **Wie op donderdag bevalt, heeft tot en met maandag.** Drie dagen later is het zondag, en de Algemene termijnenwet eist twee gewone dagen.
De tweede zin van lid 7 spreekt van "later dan de derde dag"; letterlijk genomen gaat er dan op maandag al een melding uit, terwijl de aangifte op tijd is.
Hier volgt de melding de verlengde termijn. -/
theorem art1_19e_donderdag :
    (art1_19e_uiterlijk (Datum.nr ⟨2024, 2, 8⟩)).map Kalender.datumVan = some ⟨2024, 2, 12⟩ ∧
      art1_19e_meldenAanOM (Datum.nr ⟨2024, 2, 8⟩) (Datum.nr ⟨2024, 2, 12⟩) = false := by decide +kernel

/-- Art. 1:19e lid 8, 1:19h lid 3 en 1:19k lid 2: de ambtenaar stelt vast wie de aangever is met een identiteitsbewijs, of op een andere wijze uit
een AMvB. -/
@[artikel "1:19e" 8, artikel "1:19h" 3]
def art1_19e_identiteit (d : WetOpDeIdentificatieplicht.Document) (andereWijzeVolgensAmvb : Bool) : Bool :=
  WetOpDeIdentificatieplicht.art1_identiteitsbewijs d || andereWijzeVolgensAmvb

/-- Art. 1:19e lid 9: wat de aangever in elk geval opgeeft. -/
@[artikel "1:19e" 9]
inductive Geboortegegeven where
  | dagPlaatsTijdstip
  | geslacht
  | voornamen
  /-- Onder d en e: naam, geboortedag, woonplaats en woonadres "en e. zo mogelijk, het burgerservicenummer" van de moeder die is bevallen. -/
  | gegevensMoeder
  | bsnMoeder
  deriving DecidableEq, Repr

@[artikel "1:19e" 9]
def Geboortegegeven.verplicht : Geboortegegeven → Bool
  | .bsnMoeder => false
  | _ => true

/-! ## Overlijden (art. 1:19h en 1:19i) -/

/-- Wie een overlijden aangeeft. -/
@[artikel "1:19h" 1, artikel "1:19h" 2, artikel "1:19h" 5, artikel "1:19h" 6]
inductive Overlijdensaangever where
  /-- Wie er uit eigen wetenschap van weet. -/
  | uitEigenWetenschap
  /-- Wie de uitvaart regelt, gemachtigd door iemand die het uit eigen wetenschap weet; mag ook elektronisch als die weg open is. -/
  | gemachtigde
  | burgemeester
  | hulpofficierVanJustitie
  deriving DecidableEq, Repr

/-- Art. 1:19h: wie de aangifte doet. Bij een gevonden lijk altijd de hulpofficier; blijft aangifte uit binnen de termijn van de Wet op de
lijkbezorging, dan de burgemeester. -/
@[artikel "1:19h" 1, artikel "1:19h" 2, artikel "1:19h" 5, artikel "1:19h" 6]
def art1_19h_aangever (l : Aktelocatie) (kennerDoetTijdigAangifte gemachtigdeDoetTijdigAangifte : Bool) : Overlijdensaangever :=
  match l with
  | .onbekend _ | .installatieOpZee _ => .hulpofficierVanJustitie
  | _ => if kennerDoetTijdigAangifte then .uitEigenWetenschap else if gemachtigdeDoetTijdigAangifte then .gemachtigde else .burgemeester

vereist WetOpDeLijkbezorging art "16" voor art1_19h_aangever omdat "art. 1:19h lid 2 en 5: de termijn voor begraving of crematie"

/-- Art. 1:19h lid 4: gegevens over de overledene; geboorteplaats en -dag voor zover bekend, het tijdstip zo mogelijk. -/
@[artikel "1:19h" 4]
inductive Overlijdensgegeven where
  | naamEnGeslacht
  | geboorteplaatsEnDag
  | plaatsEnDagOverlijden
  | tijdstip
  | burgerlijkeStaat
  | laatsteAdres
  deriving DecidableEq, Repr

@[artikel "1:19h" 4]
def Overlijdensgegeven.altijd : Overlijdensgegeven → Bool
  | .geboorteplaatsEnDag | .tijdstip => false
  | _ => true

/-- De akten na een geboorte. -/
@[artikel "1:19i" 1, artikel "1:19i" 2]
inductive Standakte where
  | geboorte
  | overlijden
  /-- De akte van art. 1:19i lid 1, in het register van overlijden; ook een gekozen naam komt daarin (art. 1:5 lid 8). -/
  | levenloosGeboren
  deriving DecidableEq, Repr

/-- Art. 1:19i: welke akten? `levend`: levend geboren; `overledenVoorAangifte`: gestorven binnen de aangiftetermijn en vóór de aangifte. -/
@[artikel "1:19i" 1, artikel "1:19i" 2, artikel "1:19i" 3, artikel "1:19i" 4]
def art1_19i_akten (levend overledenVoorAangifte : Bool) : List Standakte :=
  if !levend then [.levenloosGeboren] else if overledenVoorAangifte then [.geboorte, .overlijden] else [.geboorte]

/-- **Een kind dat één ademtocht leefde krijgt twee akten, een levenloos geboren kind één, en geen geboorteakte.** -/
theorem art1_19i_verschil : (art1_19i_akten true true).length = 2 ∧ (art1_19i_akten false false).contains .geboorte = false := by decide

/-! ## Attestatie de vita (art. 1:19k) -/

/-- Art. 1:19k lid 1 en 2: wie zijn gewone verblijfplaats in Nederland heeft, verschijnt in persoon met een identiteitsbewijs, tenzij dat verschijnen
onmogelijk is. De vorm volgt uit de Overeenkomst van Parijs van 10 september 1998 (Trb. 2004, 283). Een ander verdragsland kan een vertaling
laten maken (lid 5). -/
@[artikel "1:19k" 1, artikel "1:19k" 2, artikel "1:19k" 4, artikel "1:19k" 5]
def art1_19k_afgeven (verblijftInNederland inPersoon onmogelijk : Bool) (d : WetOpDeIdentificatieplicht.Document) : Bool :=
  verblijftInNederland && (inPersoon || onmogelijk) && WetOpDeIdentificatieplicht.art1_identiteitsbewijs d

/-- Art. 1:19k lid 3 (attestatie de vita) en 1:49a lid 4 (verklaring van huwelijksbevoegdheid): zes maanden geldig vanaf de afgifte. -/
@[artikel "1:19k" 3, artikel "1:49a" 4]
def art1_19k_geldig (afgifte op : Dag) : Bool := decide (afgifte ≤ op) && decide (op < Kalender.maandenLater afgifte 6)

end Wetgeving.BurgerlijkWetboek
