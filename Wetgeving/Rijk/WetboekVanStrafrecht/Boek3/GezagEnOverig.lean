import Wetgeving.Rijk.Gemeentewet.H11.OpenbareOrde
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Scheepvaart
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Valsheid
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.VeiligheidEnOrde
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Buitengaats

/-!
# Wetboek van Strafrecht, Boek 3, titel III tot en met IX: overige overtredingen, en de slotbepaling (art. 443–479)

Bron: BWBR0001854, toestand 1 januari 2024, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-02-09>

Art. 469, 470a en 476 zijn vervallen, net als art. 471 lid 1 onder 3°; art. 451, 452, 454–457, 473, 477 en 478 staan niet (meer)
in de tekst.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Titel III: openbaar gezag -/

/-- Art. 443: een noodverordening overtreden. -/
@[artikel "443"]
def art443 : Strafbepaling := strafbaar sr!"443" 0 (hechtenisOfBoete (.maanden 3) .tweede)
/-- Art. 443: een algemeen voorschrift van politie, krachtens de Gemeentewet in buitengewone omstandigheden uitgevaardigd door de
burgemeester, de voorzitter van de veiligheidsregio of de commissaris van de Koning, en afgekondigd. Of het voorschrift op het uur van de overtreding
geldt, zegt art. 176 Gemeentewet. -/
@[artikel "443"]
def art443_vervuld (voorschrift : Gemeentewet.Noodverordening) (uur : Nat) (doorBevoegdOrgaan overtreden : Bool) : Bool :=
  voorschrift.geldt uur && doorBevoegdOrgaan && overtreden

/-- **Wijst de raad de noodverordening af, dan is overtreding na vierentwintig uur niet meer strafbaar**, tenzij de burgemeester beroep
instelt (art. 176 lid 4 Gemeentewet). -/
theorem art443_raadWijstAf (n : Gemeentewet.Noodverordening) (v : Gemeentewet.Bekrachtigingsvergadering) (uur : Nat) (o b : Bool)
    (hv : n.beslissendeVergadering = some v) (ha : v.bekrachtigd = false) (hb : n.beroep = none) (hu : v.uur + 24 < uur) :
    art443_vervuld n uur o b = false := by
  have : n.einde = some (v.uur + 24) := by simp [Gemeentewet.Noodverordening.einde, hv, ha, hb]
  simp [art443_vervuld, Gemeentewet.Noodverordening.geldt, this, Nat.not_le.2 hu]

/-- Vóór de bekendmaking is overtreding niet strafbaar, hoe ernstig de omstandigheden ook zijn. -/
theorem art443_voorBekendmaking (n : Gemeentewet.Noodverordening) (uur : Nat) (o b : Bool) (h : uur < n.bekendgemaakt) :
    art443_vervuld n uur o b = false := by
  simp [art443_vervuld, Gemeentewet.Noodverordening.geldt, Nat.not_le.2 h]

/-- **Een noodverordening overtreden is een overtreding, een noodbevel negeren een misdrijf.** De maxima zijn even hoog (drie
maanden, tweede categorie), maar bij art. 184 is het gevangenisstraf, en telt opzet. Dezelfde maatregel weegt dus anders naar
gelang de burgemeester haar als voorschrift of als bevel geeft. -/
theorem noodverordening_noodbevel : art443.hechtenis = art184.gevangenis ∧ art443.straf.gevangenisstraf = none ∧
    art443.straf.geldboete = art184.straf.geldboete ∧ art443.overtredingVerjaring = some 3 ∧ art184.verjaring = some 6 := by decide

/-- Art. 444: als getuige, deskundige of tolk wegblijven. -/
@[artikel "444"]
def art444 : Strafbepaling := strafbaar sr!"444" 0 (alleenBoete .eerste)
/-- Art. 445: als naaste, voogd of curator niet voor de rechter verschijnen. -/
@[artikel "445"]
def art445 : Strafbepaling := strafbaar sr!"445" 0 (alleenBoete .eerste)
/-- Waarom iemand voor de rechter moet komen. -/
@[artikel "444", artikel "445"]
inductive Oproeping where
  | getuigeDeskundigeOfTolk
  /-- Bloed- of aanverwant, echtgenoot, voogd of curator in zaken van een minderjarige, een onder curatele (te) stellen persoon of
  iemand in een psychiatrisch ziekenhuis. -/
  | naaste (gemachtigdeToegelatenEnVerschenen : Bool)
  deriving DecidableEq, Repr
/-- Art. 444 en 445: welke bepaling geldt voor wie wettelijk is opgeroepen en wegblijft? -/
@[artikel "444", artikel "445"]
def Oproeping.toepasselijk (opgeroepen verschenen geldigeReden : Bool) : Oproeping → Option Strafbepaling
  | .getuigeDeskundigeOfTolk => art444.als (opgeroepen && !verschenen && !geldigeReden)
  | .naaste g => art445.als (opgeroepen && !verschenen && !g && !geldigeReden)

/-- **Wegblijven is goedkoop, komen en zwijgen niet.** Een getuige die wegblijft riskeert ten hoogste € 550; wie opzettelijk niet
voldoet aan zijn plicht als getuige in een strafzaak, zes maanden gevangenisstraf (art. 192). Ook opzettelijk wegblijven kan
onder dat artikel vallen. -/
theorem getuige_wegblijven : art444.hechtenis = 0 ∧ art444.overtredingsmaxima.geldboete = 550 ∧
    art192_lid1_onder1.gevangenis = maand 6 := by decide

/-- Art. 446: gevorderd hulpbetoon weigeren. -/
@[artikel "446"]
def art446 : Strafbepaling := strafbaar sr!"446" 0 (alleenBoete .eerste)
/-- Art. 446: bij gevaar voor de algemene veiligheid of een misdrijf op heterdaad, en alleen als helpen zonder dadelijk gevaar
kan. -/
@[artikel "446"]
def art446_vervuld (algemeenGevaar misdrijfOpHeterdaad gevorderdDoorOpenbareMacht kanZonderDadelijkGevaar weigert : Bool) : Bool :=
  (algemeenGevaar || misdrijfOpHeterdaad) && gevorderdDoorOpenbareMacht && kanZonderDadelijkGevaar && weigert

/-- Art. 446a: buiten het rechtsgebied van een rechtbank de officier van justitie niet tijdig inlichten, met het onderdeel. -/
@[artikel "446a"]
def art446a (onderdeel : Nat) : Strafbepaling := strafbaar sr!"446a" 0 (hechtenisOfBoete (.maanden 3) .tweede) onderdeel
/-- Wat er buiten het rechtsgebied van een rechtbank gebeurde. -/
@[artikel "446a"]
inductive OptredenBuitengaats where
  /-- 1°: een bevoegdheid van art. 539b Sv uitgeoefend. -/ | bevoegdheidUitgeoefend
  /-- 2°: een aangehouden verdachte of voorwerp overgeleverd gekregen. -/ | verdachteOfVoorwerpOvergeleverd
  /-- 3°: op last van het openbaar ministerie iemand aangehouden. -/ | aangehoudenOpLast
  deriving DecidableEq, Repr
/-- Art. 446a: niet onverwijld kennis geven, of niet proberen aanwijzingen te krijgen (art. 539b lid 2 en 3 Wetboek van Strafvordering). -/
@[artikel "446a"]
def OptredenBuitengaats.toepasselijk (m : WetboekVanStrafvordering.Meldplicht539b) (o : OptredenBuitengaats) : Option Strafbepaling :=
  (art446a (match o with | .bevoegdheidUitgeoefend => 1 | .verdachteOfVoorwerpOvergeleverd => 2 | .aangehoudenOpLast => 3)).als
    (!m.nagekomen)

/-- Art. 447: een openbare bekendmaking afscheuren of beschadigen. -/
@[artikel "447"]
def art447 : Strafbepaling := strafbaar sr!"447" 0 (alleenBoete .eerste)
/-- Art. 447: de bestanddelen. -/
@[artikel "447"]
def art447_vervuld (bekendmakingBevoegdGezag wederrechtelijk afgescheurdOnleesbaarOfBeschadigd : Bool) : Bool :=
  bekendmakingBevoegdGezag && wederrechtelijk && afgescheurdOnleesbaarOfBeschadigd

/-- Art. 447a: plichten rond een teboekgesteld schip of luchtvaartuig, met het onderdeel. -/
@[artikel "447a"]
def art447a (onderdeel : Nat) : Strafbepaling := strafbaar sr!"447a" 0 (alleenBoete .tweede) onderdeel
/-- Art. 447a: 1° een plicht voor schepen uit Boek 8 BW niet nagekomen; 2° het brandmerk, de naam of het kenteken van een
teboekstaand schip buiten de regels om veranderd; 3° een plicht voor luchtvaartuigen (art. 8:1304 lid 2 en 8:1321) niet
nagekomen. -/
@[artikel "447a"]
def art447a_toepasselijk (scheepsplichtGeschonden merkVeranderd volgensAmvb luchtvaartuigplichtGeschonden : Bool) :
    Option Strafbepaling :=
  (art447a 1).als scheepsplichtGeschonden <|> (art447a 2).als (merkVeranderd && !volgensAmvb) <|>
    (art447a 3).als luchtvaartuigplichtGeschonden

/-- Art. 447b: een reis- of identiteitsbewijs niet inleveren. -/
@[artikel "447b"]
def art447b : Strafbepaling := strafbaar sr!"447b" 0 (alleenBoete .tweede)
/-- Art. 447b: hij is de houder niet, of het document moet worden ingeleverd. Na een mondeling bevel telt meteen, na een
aangetekende brief in persoon na veertien dagen. -/
@[artikel "447b"]
def art447b_vervuld (voorhanden houder moetIngeleverd mondelingBevolen ingeleverd : Bool) (dagenNaBrief : Option Nat) : Bool :=
  voorhanden && (!houder || moetIngeleverd) && !ingeleverd && (mondelingBevolen || dagenNaBrief.any (decide <| 14 < ·))

/-- Art. 447c: onware gegevens verstrekken voor een verstrekking of tegemoetkoming. -/
@[artikel "447c"]
def art447c : Strafbepaling := strafbaar sr!"447c" 0 (hechtenisOfBoete (.maanden 6) .derde)
/-- Art. 447d: gegevens daarvoor niet tijdig verstrekken. -/
@[artikel "447d"]
def art447d : Strafbepaling := strafbaar sr!"447d" 0 (hechtenisOfBoete (.maanden 6) .derde)
/-- Art. 447c en 447d: welk artikel geldt? `weetOfMoetVermoedenOnwaar`: hij weet of moet vermoeden dat de gegevens niet kloppen;
`vanBelang`: ze zijn werkelijk van belang voor recht, hoogte of duur. Opzet is niet vereist. -/
@[artikel "447c", artikel "447d"]
def Uitkeringsfeit.overtreding (f : Uitkeringsfeit) (weetOfMoetVermoedenOnwaar vanBelang : Bool) : Option Strafbepaling :=
  art447c.als (vanBelang && f.onwareGegevensVerstrekt && !f.doorValsheidInGeschrift && weetOfMoetVermoedenOnwaar) <|>
    art447d.als (vanBelang && f.gegevensVerzwegen)

/-- **Elke uitkeringsfraude is ook de overtreding.** Wie opzettelijk gegevens verzwijgt die van belang zijn, pleegt art. 227b én
art. 447d. De keuze scheelt vier jaar gevangenisstraf tegen zes maanden hechtenis, en twaalf jaar verjaring tegen drie. -/
theorem uitkering_dubbel (f : Uitkeringsfeit) (h : f.toepasselijk.isSome = true) (w : Bool) (hw : w = true) :
    (f.overtreding w true).isSome = true ∧ art227b.gevangenis = 8 * art447d.hechtenis ∧ art227b.verjaring = some 12 ∧
      art447d.overtredingVerjaring = some 3 := by
  subst hw
  refine ⟨?_, by decide⟩
  obtain ⟨a, b, c, d, e, g⟩ := f
  revert h; revert a b c d e g; decide

/-- Art. 447e: geen identiteitsbewijs tonen of niet meewerken aan vingerafdrukken. -/
@[artikel "447e"]
def art447e : Strafbepaling := strafbaar sr!"447e" 0 (alleenBoete .tweede)
/-- Art. 447e: `plicht`: de verplichting volgt uit een van de elf genoemde wetten, waaronder de Wet op de identificatieplicht en dit
wetboek. -/
@[artikel "447e"]
def art447e_vervuld (plicht getoondOfMeegewerkt : Bool) : Bool := plicht && !getoondOfMeegewerkt

/-- Art. 447e bij de plicht uit art. 2 van de Wet op de identificatieplicht: `getoond` is het document dat iemand liet zien. Alleen een
identiteitsbewijs van art. 1 van die wet telt. -/
@[artikel "447e"]
def art447e_identificatieplicht (geboren op : Datum) (vorderingDoorBevoegde : Bool)
    (getoond : Option WetOpDeIdentificatieplicht.Document) : Bool :=
  art447e_vervuld (WetOpDeIdentificatieplicht.art2_toonplicht geboren op vorderingDoorBevoegde)
    (getoond.any WetOpDeIdentificatieplicht.art1_identiteitsbewijs)

/-- **Wie nog geen veertien is of niet bevoegd wordt gevraagd, hoeft niets te tonen.** -/
theorem art447e_zonderPlicht (geboren op : Datum) (v : Bool) (d : Option WetOpDeIdentificatieplicht.Document)
    (h : v = false ∨ geboren.leeftijdBereikt op 14 = false) : art447e_identificatieplicht geboren op v d = false := by
  cases h with
  | inl h => simp [art447e_identificatieplicht, art447e_vervuld, WetOpDeIdentificatieplicht.art2_toonplicht, h]
  | inr h => simp [art447e_identificatieplicht, art447e_vervuld, WetOpDeIdentificatieplicht.art2_toonplicht, h]

/-- **Een nooddocument tonen helpt niet.** Op de veertiende verjaardag begint de plicht; wie dan alleen een laissez-passer of een
verlopen paspoort laat zien, is net zo strafbaar als wie niets toont. -/
theorem art447e_verkeerdDocument :
    art447e_identificatieplicht ⟨2010, 2, 9⟩ ⟨2024, 2, 9⟩ true none = true ∧
    art447e_identificatieplicht ⟨2010, 2, 9⟩ ⟨2024, 2, 9⟩ true (some (.reisdocument .nooddocument true)) = true ∧
    art447e_identificatieplicht ⟨2010, 2, 9⟩ ⟨2024, 2, 9⟩ true (some (.reisdocument .nationaalPaspoort false)) = true ∧
    art447e_identificatieplicht ⟨2010, 2, 9⟩ ⟨2024, 2, 9⟩ true (some (.identiteitskaart true)) = false ∧
    art447e_identificatieplicht ⟨2010, 2, 10⟩ ⟨2024, 2, 9⟩ true none = false := by decide

/-- **Zwijgen en liegen over je identiteit kosten evenveel.** Wie geen identiteitsbewijs toont (art. 447e) en wie een valse naam
opgeeft (art. 435 onder 4°) krijgen dezelfde boete. Een vals document gebruiken is wel een misdrijf (art. 231). -/
theorem identiteit_gelijk : art447e.straf = (art435 4).straf := by decide

/-- De strafbepalingen van titel III van Boek 3. -/
def boek3_titelIII : List Strafbepaling :=
  [art443, art444, art445, art446, art446a 1, art446a 2, art446a 3, art447, art447a 1, art447a 2, art447a 3, art447b, art447c, art447d,
   art447e]

/-! ## Titel IV–VI: burgerlijke staat, hulpbehoevenden en zeden -/

/-- Art. 448: een geboorte of overlijden niet aangeven. -/
@[artikel "448"]
def art448 : Strafbepaling := strafbaar sr!"448" 0 (alleenBoete .eerste)
/-- Art. 448: alleen als er een wettelijke aangifteplicht is. -/
@[artikel "448"]
def art448_vervuld (aangifteplichtGeboorteOfOverlijden aangegeven : Bool) : Bool := aangifteplichtGeboorteOfOverlijden && !aangegeven

/-- Art. 449 lid 1: een religieus huwelijk vóór het burgerlijke. -/
@[artikel "449" 1]
def art449_lid1 : Strafbepaling := strafbaar sr!"449" 1 (alleenBoete .tweede)
/-- Art. 449 lid 2: herhaling binnen twee jaar. -/
@[artikel "449" 2]
def art449_lid2 : Strafbepaling := strafbaar sr!"449" 2 (hechtenisOfBoete (.maanden 6) .derde)
/-- Art. 449: welk lid geldt? De partijen moeten vooraf hebben laten blijken dat zij burgerlijk zijn gehuwd; dat zij het zijn, is
niet genoeg. Alleen de bedienaar is strafbaar. Een geregistreerd partnerschap telt hier niet als huwelijk (art. 90octies). -/
@[artikel "449" 1, artikel "449" 2]
def art449_toepasselijk (bedienaar plechtigheidVerricht burgerlijkHuwelijkGebleken : Bool) (dagenSindsVeroordeling : Option Nat) :
    Option Strafbepaling :=
  (if recidiveBinnen (jaar 2) dagenSindsVeroordeling then art449_lid2 else art449_lid1).als
    (bedienaar && plechtigheidVerricht && !burgerlijkHuwelijkGebleken)

/-- **Partners met een geregistreerd partnerschap kunnen niet kerkelijk trouwen zonder ook burgerlijk te trouwen.** Art. 90octies
zondert art. 449 uit van de gelijkstelling. -/
theorem art449_partnerschap (d : Option Nat) (h : recidiveBinnen (jaar 2) d = false) :
    art449_toepasselijk true true (art90octies_gelijk sr!"449" false true) d = some art449_lid1 ∧
    art90octies_gelijk sr!"379" false true = true := by
  refine ⟨?_, by decide⟩
  simp [art449_toepasselijk, h, show art90octies_gelijk sr!"449" false true = false by decide, Strafbepaling.als]

/-- Art. 450: iemand in ogenblikkelijk levensgevaar niet helpen. -/
@[artikel "450"]
def art450 : Strafbepaling := strafbaar sr!"450" 0 (hechtenisOfBoete (.maanden 3) .tweede)
/-- Art. 450: de bestanddelen. -/
@[artikel "450"]
def art450_vervuld (getuigeVanLevensgevaar konHelpenZonderGevaar hulpVerleendOfVerschaft overleden : Bool) : Bool :=
  getuigeVanLevensgevaar && konHelpenZonderGevaar && !hulpVerleendOfVerschaft && overleden

/-- **Wie een drenkeling laat verdrinken is strafbaar, tenzij een ander hem redt.** De plicht te helpen geldt altijd, de straf hangt
van de afloop af. -/
theorem art450_afloop (g k h : Bool) : art450_vervuld g k h false = false := by simp [art450_vervuld]

/-- Art. 430b: kennelijk dronken op de openbare weg. Tot 1 juli 2024 was dit art. 453; de tekst en de straf zijn gelijk. -/
@[artikel "430b"]
def art430b : Strafbepaling := strafbaar sr!"430b" 0 (hechtenisOfBoete (.dagen 12) .eerste)
/-- Art. 430b: de bestanddelen. -/
@[artikel "430b"]
def art430b_vervuld (kennelijkDronken opOpenbareWeg : Bool) : Bool := kennelijkDronken && opOpenbareWeg

/-- **Dronken over straat lopen is zwaarder bestraft dan dronken de orde verstoren.** Art. 430b stelt twaalf dagen hechtenis op de
dronkenschap alleen, art. 426 lid 1 zes dagen als daar ordeverstoring of gevaar bij komt. Pas bij herhaling keert het om, met
veertien dagen. Of men art. 426 als bijzondere bepaling ziet, bepaalt dus of verstoring de dader voordeel geeft. -/
theorem dronkenschap_omgekeerd : art430b.hechtenis = 2 * art426_lid1.hechtenis ∧ art430b.straf.geldboete = art426_lid1.straf.geldboete ∧
    art430b.hechtenis < art426_lid2.hechtenis := by decide

/-- De strafbepalingen van titel IV en V van Boek 3. Titel VI is leeg sinds art. 453 naar art. 430b (titel II) is verplaatst. -/
def boek3_titelIVtotVI : List Strafbepaling := [art448, art449_lid1, art449_lid2, art450]

/-! ## Titel VII: veldpolitie -/

/-- Art. 458: pluimvee op bezaaide grond of in tuinen laten lopen. -/
@[artikel "458"]
def art458 : Strafbepaling := strafbaar sr!"458" 0 (alleenBoete .eerste)
/-- Art. 459: vee laten lopen op grond met gewas, weiland, hakbos of rijswaard. -/
@[artikel "459"]
def art459 : Strafbepaling := strafbaar sr!"459" 0 (alleenBoete .eerste)
/-- Art. 460: zelf op zulke grond zijn. -/
@[artikel "460"]
def art460 : Strafbepaling := strafbaar sr!"460" 0 (alleenBoete .eerste)
/-- Art. 461: verboden toegang. -/
@[artikel "461"]
def art461 : Strafbepaling := strafbaar sr!"461" 0 (alleenBoete .eerste)

/-- De soort grond (art. 458–461). -/
@[artikel "458", artikel "459", artikel "460", artikel "461"]
structure Grond where
  tuin : Bool := false
  /-- Bezaaid, bepoot of beplant. -/
  beplant : Bool := false
  /-- Klaargemaakt om te bezaaien, bepoten of beplanten. -/
  gereedgemaakt : Bool := false
  weiOfHooiland : Bool := false
  hakbosOfRijswaard : Bool := false
  /-- Van een ander, met een voor de betreder duidelijk toegangsverbod van de rechthebbende. -/
  verbodenToegang : Bool := false
  deriving DecidableEq, Repr

/-- Wie of wat er op de grond is. -/
@[artikel "458", artikel "459", artikel "460", artikel "461"]
inductive Betreder where
  /-- Niet uitvliegend pluimgedierte van de dader. -/ | pluimvee
  | vee
  /-- De dader zelf, met de maand van het jaar. -/ | persoon (maand : Nat)
  deriving DecidableEq, Repr

/-- Art. 458–461: welke bepaling geldt voor wie daartoe niet gerechtigd is? -/
@[artikel "458", artikel "459", artikel "460", artikel "461"]
def Grond.toepasselijk (g : Grond) (gerechtigd : Bool) (b : Betreder) : Option Strafbepaling :=
  if gerechtigd then none else match b with
  | .pluimvee => art458.als (g.tuin || g.beplant)
  | .vee => art459.als (g.tuin || g.beplant || g.gereedgemaakt || g.weiOfHooiland || g.hakbosOfRijswaard) <|> art461.als g.verbodenToegang
  | .persoon m => art460.als (g.beplant || g.gereedgemaakt || (g.weiOfHooiland && decide (5 ≤ m) && decide (m ≤ 10))) <|>
      art461.als g.verbodenToegang

/-- **Een weiland mag in de winter zonder toestemming worden betreden, tenzij er een bord staat.** Van mei tot en met oktober is
betreden steeds verboden; daarbuiten hangt het van een duidelijk toegangsverbod af. -/
theorem weiland_winter (m : Nat) (h : m < 5 ∨ 10 < m) :
    ({ weiOfHooiland := true } : Grond).toepasselijk false (.persoon m) = none ∧
    ({ weiOfHooiland := true, verbodenToegang := true } : Grond).toepasselijk false (.persoon m) = some art461 := by
  have h' : (decide (5 ≤ m) && decide (m ≤ 10)) = false := by
    rcases h with h | h <;> simp <;> omega
  simp only [Grond.toepasselijk, Bool.true_and, h']
  exact ⟨rfl, rfl⟩

/-- De strafbepalingen van titel VII van Boek 3. -/
def boek3_titelVII : List Strafbepaling := [art458, art459, art460, art461]

/-! ## Titel VIII: ambtsovertredingen -/

/-- Art. 462: een afschrift van een nog niet ondertekend vonnis uitgeven. -/
@[artikel "462"]
def art462 : Strafbepaling := strafbaar sr!"462" 0 (alleenBoete .eerste)
/-- Art. 462: de bestanddelen. -/
@[artikel "462"]
def art462_vervuld (bevoegdAmbtenaar afschriftOfUittrekselUitgegeven vonnisOndertekend : Bool) : Bool :=
  bevoegdAmbtenaar && afschriftOfUittrekselUitgegeven && !vonnisOndertekend

/-- Art. 463: geheime regeringsbescheiden zonder verlof overnemen of openbaar maken. -/
@[artikel "463"]
def art463 : Strafbepaling := strafbaar sr!"463" 0 (hechtenisOfBoete (.maanden 2) .tweede)
/-- Art. 463: de bestanddelen. -/
@[artikel "463"]
def art463_vervuld (ambtenaar verlof geheimeRegeringsbescheiden overgenomen openbaarGemaakt : Bool) : Bool :=
  ambtenaar && !verlof && geheimeRegeringsbescheiden && (overgenomen || openbaarGemaakt)

/-- Art. 464: iemand zonder bevel of uitspraak opsluiten of opnemen, of het register niet bijhouden. -/
@[artikel "464"]
def art464 : Strafbepaling := strafbaar sr!"464" 0 (hechtenisOfBoete (.maanden 1) .tweede)
/-- Art. 464: het hoofd van een strafinrichting, rijksinrichting voor kinderbescherming of psychiatrisch ziekenhuis. -/
@[artikel "464"]
def art464_vervuld (hoofdVanInrichting opgenomenOfGehouden bevelOfUitspraakGetoond ingeschreven : Bool) : Bool :=
  hoofdVanInrichting && opgenomenOfGehouden && (!bevelOfUitspraakGetoond || !ingeschreven)

/-- Art. 465: huwelijk voltrekken zonder de vereiste bewijsstukken. -/
@[artikel "465"]
def art465 : Strafbepaling := strafbaar sr!"465" 0 (alleenBoete .tweede)
/-- Art. 466: andere voorschriften over registers, akten of huwelijksformaliteiten schenden. -/
@[artikel "466"]
def art466 : Strafbepaling := strafbaar sr!"466" 0 (alleenBoete .eerste)
/-- Art. 467: een akte niet in de registers opnemen. -/
@[artikel "467"]
def art467 : Strafbepaling := strafbaar sr!"467" 0 (alleenBoete .tweede)
/-- Art. 468: verplichte opgaven niet doen: de ambtenaar van de burgerlijke stand (1°) of aan hem (2°). -/
@[artikel "468"]
def art468 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"468" 0 (alleenBoete .eerste) onderdeel

/-- Art. 468a: wie telt bij het artikel als ambtenaar van de burgerlijke stand? Ook ieder die een register moet bewaren, maar alleen
voor art. 466–468. -/
@[artikel "468a"]
def art468a_ambtenaar (a : Artikelnr) (ambtenaarBurgerlijkeStand bewaartRegister : Bool) : Bool :=
  ambtenaarBurgerlijkeStand || (bewaartRegister && srs!"466 t/m 468".bevat a)

/-- Een verzuim bij de burgerlijke stand. -/
@[artikel "465", artikel "466", artikel "467", artikel "468"]
inductive Standsverzuim where
  | bewijsstukkenHuwelijkNietGevraagd
  | akteNietOpgenomen
  | opgaveNietGedaan
  /-- Een ambtenaar deed zijn verplichte opgave aan de burgerlijke stand niet. -/
  | opgaveAanBurgerlijkeStandNietGedaan
  | anderVoorschrift
  deriving DecidableEq, Repr

/-- Art. 465–468: welke bepaling geldt? De eerste drie zijn bijzonder tegenover art. 466 en gaan voor. -/
@[artikel "465", artikel "466", artikel "467", artikel "468", artikel "468a"]
def Standsverzuim.toepasselijk (ambtenaarBurgerlijkeStand bewaartRegister andereAmbtenaar : Bool) (v : Standsverzuim) :
    Option Strafbepaling :=
  let b := match v with
    | .bewijsstukkenHuwelijkNietGevraagd => art465 | .akteNietOpgenomen => art467 | .opgaveNietGedaan => art468 1
    | .opgaveAanBurgerlijkeStandNietGedaan => art468 2 | .anderVoorschrift => art466
  b.als (if v == .opgaveAanBurgerlijkeStandNietGedaan then andereAmbtenaar
    else art468a_ambtenaar b.plaats.artikel ambtenaarBurgerlijkeStand bewaartRegister)

/-- **Een bewaarder van het register die een huwelijk zonder stukken voltrekt, valt buiten art. 465.** De ruime omschrijving van
art. 468a begint bij art. 466. Interpretatiekeuze: art. 466, dat ook formaliteiten vóór het huwelijk noemt, vangt hem niet op,
omdat art. 465 dat verzuim bijzonder regelt; neemt men art. 466 wel, dan is het de eerste categorie. -/
theorem art468a_zonder465 : Standsverzuim.toepasselijk false true false .bewijsstukkenHuwelijkNietGevraagd = none ∧
    Standsverzuim.toepasselijk false true false .akteNietOpgenomen = some art467 := by decide

/-- De strafbepalingen van titel VIII van Boek 3. -/
def boek3_titelVIII : List Strafbepaling := [art462, art463, art464, art465, art466, art467, art468 1, art468 2]

/-! ## Titel IX: scheepvaart -/

/-- Art. 470: zonder de vereiste scheepspapieren varen. -/
@[artikel "470"]
def art470 : Strafbepaling := strafbaar sr!"470" 0 (alleenBoete .eerste)
/-- Art. 470: de bestanddelen; het schip hoeft niet Nederlands te zijn. -/
@[artikel "470"]
def art470_vervuld (r : Boordrol) (allePapierenAanBoord : Bool) : Bool := r == .schipper && !allePapierenAanBoord

/-- Art. 471 lid 1: dagboeken en register, met het onderdeel. -/
@[artikel "471" 1]
def art471_lid1 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"471" 1 (alleenBoete .tweede) onderdeel
/-- Art. 471 lid 2: herhaling binnen twee jaar. -/
@[artikel "471" 2]
def art471_lid2 : Strafbepaling := strafbaar sr!"471" 2 (hechtenisOfBoete (.maanden 2) .tweede)
/-- Art. 471a: art. 539u van het Wetboek van Strafvordering overtreden. -/
@[artikel "471a"]
def art471a : Strafbepaling := strafbaar sr!"471a" 0 (hechtenisOfBoete (.maanden 3) .tweede)
/-- Art. 471a: de schipper meldt een misdrijf aan boord niet dat hij volgens art. 539u moet melden. -/
@[artikel "471a"]
def art471a_vervuld (r : Boordrol) (m : WetboekVanStrafvordering.MisdrijfAanBoord) (onverwijldGemeld : Bool) : Bool :=
  r == .schipper && m.melden && !onverwijldGemeld

/-- Een verzuim met boeken aan boord. -/
@[artikel "471", artikel "471a"]
inductive Boekverzuim where
  /-- 1°: de schipper houdt de dagboeken niet naar de regels bij of toont ze niet. -/ | dagboeken
  /-- 2°: hetzelfde voor het register van strafbare feiten; de tekst noemt art. 539u Sv, bedoeld is 539v. -/ | registerStrafbareFeiten
  /-- 4°: eigenaar, rompbevrachter, boekhouder of schipper weigert belanghebbenden inzage of afschrift. -/ | inzageGeweigerd
  deriving DecidableEq, Repr
/-- Art. 471: welke bepaling geldt aan boord van een Nederlands vaartuig? -/
@[artikel "471" 1, artikel "471" 2]
def Boekverzuim.toepasselijk (nederlands : Bool) (dagenSindsVeroordeling : Option Nat) (v : Boekverzuim) : Option Strafbepaling :=
  (if recidiveBinnen (jaar 2) dagenSindsVeroordeling then art471_lid2
    else art471_lid1 (match v with | .dagboeken => 1 | .registerStrafbareFeiten => 2 | .inzageGeweigerd => 4)).als nederlands

/-- **Art. 471 wijst naar het verkeerde artikel.** Lid 1 onder 2° noemt "het register van strafbare feiten, bedoeld in artikel 539u" Sv, maar
art. 539u regelt de melding van misdrijven aan boord; het register staat in art. 539v. Wij lezen 539v. Een verzwegen misdrijf (art. 471a) kost
tot drie maanden hechtenis, een slecht bijgehouden register alleen een boete van dezelfde categorie. -/
theorem register_lichterDanMelding : (art471_lid1 2).hechtenis = 0 ∧ art471a.hechtenis = maand 3 ∧
    (art471_lid1 2).straf.geldboete = art471a.straf.geldboete := by decide

/-- Art. 472: geboorte of overlijden op zeereis niet inschrijven of melden. -/
@[artikel "472"]
def art472 : Strafbepaling := strafbaar sr!"472" 0 (alleenBoete .eerste)
/-- Art. 472: de bestanddelen. -/
@[artikel "472"]
def art472_vervuld (r : Boordrol) (nederlandsVaartuig geboorteOfSterfgevalOpZeereis plichtNagekomen : Bool) : Bool :=
  r == .schipper && nederlandsVaartuig && geboorteOfSterfgevalOpZeereis && !plichtNagekomen
/-- Art. 474: de bijkomende plichten bij hulpverlening op zee niet nakomen. -/
@[artikel "474"]
def art474 : Strafbepaling := strafbaar sr!"474" 0 (hechtenisOfBoete (.maanden 3) .tweede)
/-- Art. 474: `plicht`: art. 358a lid 2 of 785 van het Wetboek van Koophandel. -/
@[artikel "474"]
def art474_vervuld (r : Boordrol) (plicht nagekomen : Bool) : Bool := r == .schipper && plicht && !nagekomen

/-- **Art. 785 van het Wetboek van Koophandel is langs twee wegen strafbaar.** Art. 414 noemt voor de hulpplicht "het eerste lid van
artikel 358a of van artikel 785", art. 474 "het tweede lid". Opzettelijk niet helpen kost drie jaar, de bijkomende plichten
schenden drie maanden hechtenis. -/
theorem hulpplicht_verhouding : art414.gevangenis = 12 * art474.hechtenis := by decide

/-- Art. 475: plichten uit art. 38a van de Wet zeevarenden schenden. -/
@[artikel "475"]
def art475 : Strafbepaling := strafbaar sr!"475" 0 (alleenBoete .tweede)
/-- Art. 475: de bestanddelen. -/
@[artikel "475"]
def art475_vervuld (plichtArt38a nagekomen : Bool) : Bool := plichtArt38a && !nagekomen

/-- De strafbepalingen van titel IX van Boek 3. -/
def boek3_titelIX : List Strafbepaling :=
  [art470, art471_lid1 1, art471_lid1 2, art471_lid1 4, art471_lid2, art471a, art472, art474, art475]

/-! ## Algemene slotbepaling -/

/-- Art. 479: het wetboek treedt pas in werking als een andere wet dat regelt; het bepaalt zelf geen datum. -/
@[artikel "479"]
def art479_inWerking (bijWetGeregeld : Option Datum) (d : Datum) : Bool := bijWetGeregeld.any (decide <| ·.nr ≤ d.nr)

/-- Zonder zo'n wet geldt het wetboek op geen enkele dag. -/
theorem art479_zonderWet (d : Datum) : art479_inWerking none d = false := rfl

end Wetgeving.WetboekVanStrafrecht
