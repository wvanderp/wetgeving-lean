import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BurgerlijkeStand
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# Burgerlijk Wetboek Boek 1, titel 4, afdeling 4: akten van geboorte en overlijden, attestatie de vita (art. 1:19–1:19k)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Art. 1:19c (de voorlopige naam van een vondeling) staat in `Boek1/Vondeling.lean`, omdat het met art. 1:5 lid 10 rekent.
-/

namespace Wetgeving.BurgerlijkWetboek

open AlgemeneTermijnenwet (einddag)

/-! ## Welke gemeente (art. 1:19, 1:19a, 1:19f en 1:19g) -/

/-- Waar een kind is geboren. -/
@[artikel "1:19" 1, artikel "1:19" 2, artikel "1:19a" 1, artikel "1:19a" 2]
inductive Geboorteplaats where
  | gemeente (naam : String)
  /-- In een rijdend voertuig, op een varend schip of tijdens een binnenlandse luchtreis: de gemeente waar het kind het voertuig, schip of luchtvaartuig verlaat of het schip ligplaats kiest. -/
  | onderwegInNederland (verlaatIn : String)
  /-- Zeereis of internationale luchtreis met een in Nederland geregistreerd vaartuig of luchtvaartuig. -/
  | zeeOfInternationaleVlucht
  /-- De plaats van de geboorte is niet bekend: de gemeente waar het kind is aangetroffen. -/
  | onbekend (aangetroffenIn : String)
  deriving DecidableEq, Repr

/-- Art. 1:19 en 1:19a: de gemeente waarvan de ambtenaar de geboorteakte opmaakt. -/
@[artikel "1:19" 1, artikel "1:19" 2, artikel "1:19a" 1, artikel "1:19a" 2]
def Geboorteplaats.gemeenteVanAkte : Geboorteplaats → String
  | .gemeente n | .onderwegInNederland n | .onbekend n => n
  | .zeeOfInternationaleVlucht => "'s-Gravenhage"

/-- Art. 1:19 en 1:19a: de gemeente die (ook) als geboorteplaats geldt. Voor een zeereis of internationale vlucht zegt de wet dat van 's-Gravenhage niet. -/
@[artikel "1:19" 1, artikel "1:19" 2, artikel "1:19a" 1]
def Geboorteplaats.geboortegemeente : Geboorteplaats → Option String
  | .gemeente n | .onderwegInNederland n | .onbekend n => some n
  | .zeeOfInternationaleVlucht => none

/-- **Een vondeling is voor de wet geboren waar hij is gevonden; een kind dat op zee is geboren is geen Hagenaar**, al ligt zijn akte daar. -/
theorem art1_19_geldtAls (p : Geboorteplaats) : p.geboortegemeente = (if p = .zeeOfInternationaleVlucht then none else some p.gemeenteVanAkte) := by
  cases p <;> rfl

/-- Waar iemand is overleden. -/
@[artikel "1:19f" 1, artikel "1:19f" 2, artikel "1:19f" 3, artikel "1:19g" 1, artikel "1:19g" 2]
inductive Overlijdensplaats where
  | gemeente (naam : String)
  /-- Als bij een geboorte onderweg: de gemeente waar het lijk het voertuig, schip of luchtvaartuig verlaat of het schip ligplaats kiest. -/
  | onderwegInNederland (verlaatIn : String)
  /-- Zeereis of internationale luchtreis. Art. 1:19g lid 2 geldt alleen voor een vaartuig of luchtvaartuig dat "in Nederland geregistreerd" is. -/
  | zeeOfInternationaleVlucht (inNederlandGeregistreerd : Bool)
  /-- Een "op zee gestationeerde installatie". -/
  | installatieOpZee
  /-- Niet "met voldoende nauwkeurigheid" vast te stellen. -/
  | onbekend
  deriving DecidableEq, Repr

/-- Wat er over een overlijden bekend is. -/
@[artikel "1:19f" 1, artikel "1:19f" 2, artikel "1:19f" 3]
structure Sterfgeval where
  plaats : Overlijdensplaats
  /-- De dag van overlijden is met voldoende nauwkeurigheid vast te stellen. -/
  dagBekend : Bool := true
  /-- De gemeente waar het lijk is gevonden, of in Nederland aan land gebracht. -/
  lijkIn : Option String := none
  deriving DecidableEq, Repr

/-- Art. 1:19f lid 2: "Indien een lijk is gevonden en de plaats of de dag van overlijden niet met voldoende nauwkeurigheid kan worden vastgesteld". -/
@[artikel "1:19f" 2]
def Sterfgeval.gevondenLijk (s : Sterfgeval) : Bool := s.lijkIn.isSome && (s.plaats == .onbekend || !s.dagBekend)

/-- Art. 1:19f lid 3: overleden op een installatie op zee, en het lijk wordt in Nederland aan land gebracht. -/
@[artikel "1:19f" 3]
def Sterfgeval.vanInstallatie (s : Sterfgeval) : Bool := s.lijkIn.isSome && s.plaats == .installatieOpZee

/-- Art. 1:19f en 1:19g: de gemeente waarvan de ambtenaar de akte van overlijden opmaakt. `none`: deze artikelen wijzen er geen aan, bijvoorbeeld omdat er geen lijk is, of omdat het
schip of vliegtuig niet in Nederland is geregistreerd. -/
@[artikel "1:19f" 1, artikel "1:19f" 2, artikel "1:19f" 3, artikel "1:19g" 1, artikel "1:19g" 2]
def Sterfgeval.gemeenteVanAkte (s : Sterfgeval) : Option String :=
  if s.gevondenLijk || s.vanInstallatie then s.lijkIn
  else match s.plaats with
    | .gemeente n | .onderwegInNederland n => some n
    | .zeeOfInternationaleVlucht nederlands => if nederlands then some "'s-Gravenhage" else none
    | .installatieOpZee | .onbekend => none

/-- Art. 1:19f lid 1 en 1:19g lid 1: de gemeente "waar het overlijden heeft plaatsgevonden" of die daarvoor geldt. De vindplaats van een lijk geldt daar niet voor. -/
@[artikel "1:19f" 1, artikel "1:19g" 1]
def Sterfgeval.gemeenteVanOverlijden (s : Sterfgeval) : Option String :=
  match s.plaats with
  | .gemeente n | .onderwegInNederland n => some n
  | _ => none

/-- Art. 1:19f lid 2 en 1:22 lid 2: op welke grond de akte wordt opgemaakt. Letterlijk gelezen: alleen "krachtens artikel 19f, tweede lid", niet bij een installatie op zee (lid 3). -/
@[artikel "1:19f" 2, artikel "1:22" 2]
def Sterfgeval.akte (s : Sterfgeval) : Overlijdensakte := if s.gevondenLijk then .gevondenLijk else .gewoon

/-- **Spoelt een lijk aan in Zandvoort, dan maakt Zandvoort de akte op, maar de akte zegt niet dat iemand daar is gestorven**: zij bewijst tegenover iedereen alleen dat het lijk daar is gevonden
(art. 1:19f lid 2 en 1:22 lid 2). Een sterfgeval in de trein geldt wel als sterfgeval in de gemeente waar het lijk de trein verlaat. -/
theorem art1_19f_vindplaats :
    let s : Sterfgeval := { plaats := .onbekend, lijkIn := some "Zandvoort" }
    let trein : Sterfgeval := { plaats := .onderwegInNederland "Utrecht" }
    s.gemeenteVanAkte = some "Zandvoort" ∧ s.gemeenteVanOverlijden = none ∧ (Aktefeit.overlijden s.akte).bewijstTegenIedereen = false ∧
      (Aktefeit.vindenLijk s.akte).bewijstTegenIedereen = true ∧ trein.gemeenteVanAkte = some "Utrecht" ∧ trein.gemeenteVanOverlijden = some "Utrecht" := by decide

/-- **Wordt iemand na weken dood in zijn huis gevonden, dan staat de plaats vast maar de dag niet, en dat is genoeg voor lid 2.** Op zee gestorven en in Den Helder aan land gebracht:
Den Helder. -/
theorem art1_19f_dagOnbekend (n : String) :
    ({ plaats := .gemeente n, dagBekend := false, lijkIn := some n } : Sterfgeval).gevondenLijk = true ∧ ({ plaats := .gemeente n, lijkIn := some n } : Sterfgeval).gevondenLijk = false ∧
      ({ plaats := .installatieOpZee, lijkIn := some "Den Helder" } : Sterfgeval).gemeenteVanAkte = some "Den Helder" ∧
      ({ plaats := .installatieOpZee } : Sterfgeval).gemeenteVanAkte = none := by
  simp [Sterfgeval.gevondenLijk, Sterfgeval.gemeenteVanAkte, Sterfgeval.vanInstallatie]

/-- **Alleen voor een schip of vliegtuig dat in Nederland is geregistreerd maakt Den Haag de akte op** (art. 1:19g lid 2). Sterft iemand op een vlucht met een Duits toestel, dan wijst de wet geen ambtenaar
aan. -/
theorem art1_19g_lid2_geregistreerd (nl : Bool) :
    ({ plaats := .zeeOfInternationaleVlucht nl } : Sterfgeval).gemeenteVanAkte = (if nl then some "'s-Gravenhage" else none) ∧
      ({ plaats := .zeeOfInternationaleVlucht nl } : Sterfgeval).gemeenteVanOverlijden = none := by cases nl <;> decide

/-! ### De voorlopige akte op zee (art. 1:19a lid 2 en 1:19g lid 2) -/

/-- De voorlopige akte die de gezagvoerder in het journaal schrijft. -/
@[artikel "1:19a" 2, artikel "1:19g" 2]
structure VoorlopigeAkte where
  urenNaGebeurtenis : Nat
  getuigen : Nat
  /-- Alleen bij een geboorte: de vader kan erbij zijn ("zo mogelijk"). -/
  vaderKan : Bool := false
  vaderErbij : Bool := false
  deriving DecidableEq, Repr

/-- Heeft de gezagvoerder zijn plicht vervuld? Hij schrijft de akte binnen vierentwintig uur in, met twee getuigen erbij, en bij een geboorte "zo mogelijk" de vader. -/
@[artikel "1:19a" 2, artikel "1:19g" 2]
def VoorlopigeAkte.plichtVervuld (geboorte : Bool) (v : VoorlopigeAkte) : Bool :=
  decide (v.urenNaGebeurtenis ≤ 24) && decide (2 ≤ v.getuigen) && (!geboorte || !v.vaderKan || v.vaderErbij)

/-- Hoe ver de akte is. -/
@[artikel "1:19a" 2, artikel "1:19g" 2]
structure Zeeakte where
  voorlopig : Option VoorlopigeAkte
  afschriftInDenHaag : Bool
  akteOpgemaakt : Bool
  /-- De personen op wie de akte betrekking heeft, en wie van hen een uittreksel kreeg. -/
  betrokkenen : List String
  uittrekselAan : List String := []
  deriving DecidableEq, Repr

/-- Wat er na elkaar moet gebeuren. -/
@[artikel "1:19a" 2, artikel "1:19g" 2]
inductive Zeeaktestap where
  /-- De gezagvoerder schrijft de voorlopige akte in het journaal. -/
  | inschrijven
  /-- De gezagvoerder zendt "zo spoedig mogelijk" een afschrift aan de ambtenaar van 's-Gravenhage. -/
  | afschriftZenden
  /-- Die ambtenaar maakt aan de hand daarvan de akte op. -/
  | akteOpmaken
  /-- Deze persoon krijgt een uittreksel. -/
  | uittrekselZenden (aan : String)
  deriving DecidableEq, Repr

/-- De eerstvolgende stap; `none`: alles is gedaan. -/
@[artikel "1:19a" 2, artikel "1:19g" 2]
def Zeeakte.volgende (z : Zeeakte) : Option Zeeaktestap :=
  if z.voorlopig.isNone then some .inschrijven else if !z.afschriftInDenHaag then some .afschriftZenden else if !z.akteOpgemaakt then some .akteOpmaken
  else (z.betrokkenen.find? (!z.uittrekselAan.contains ·)).map .uittrekselZenden

/-- **Schrijft de kapitein te laat in, dan heeft hij zijn plicht geschonden, maar Den Haag maakt de akte toch op.** De wet verbindt aan de termijn geen ongeldigheid. -/
theorem art1_19a_teLaat (v : VoorlopigeAkte) (b : List String) (g : Bool) :
    { v with urenNaGebeurtenis := 25 }.plichtVervuld g = false ∧
      ({ voorlopig := some { v with urenNaGebeurtenis := 25 }, afschriftInDenHaag := true, akteOpgemaakt := false, betrokkenen := b } : Zeeakte).volgende = some .akteOpmaken := by
  simp [VoorlopigeAkte.plichtVervuld, Zeeakte.volgende]

/-- **De vader hoort erbij als dat kan, maar alleen bij een geboorte.** -/
theorem art1_19a_vader : (⟨24, 2, true, false⟩ : VoorlopigeAkte).plichtVervuld true = false ∧ (⟨24, 2, true, false⟩ : VoorlopigeAkte).plichtVervuld false = true ∧
    (⟨24, 2, false, false⟩ : VoorlopigeAkte).plichtVervuld true = true ∧ (⟨24, 1, false, false⟩ : VoorlopigeAkte).plichtVervuld true = false := by decide

/-- **Klaar is de akte pas als iedereen op wie zij betrekking heeft een uittreksel heeft.** -/
theorem art1_19a_uittreksels (z : Zeeakte) (h : z.volgende = none) : z.akteOpgemaakt = true ∧ ∀ p ∈ z.betrokkenen, p ∈ z.uittrekselAan := by
  unfold Zeeakte.volgende at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp_all

/-- Lid 2, derde zin: een gegeven in de akte. De ambtenaar neemt het uit het afschrift over; ontbreekt het of blijkt het onjuist (`onjuist`), dan vult hij het "zoveel mogelijk" aan of verbetert hij het
met wat hem is gebleken. Weet hij niets beters, dan zegt de tekst niet wat er met een onjuist gegeven gebeurt; hier neemt hij het niet over (`none`). -/
@[artikel "1:19a" 2, artikel "1:19g" 2]
def art1_19a_gegeven {A : Type} (afschrift gebleken : Option A) (onjuist : Bool) : Option A := if onjuist || afschrift.isNone then gebleken else afschrift

/-- **De ambtenaar in Den Haag verbetert de kapitein alleen waar die iets mist of het mis heeft.** Een onjuist gegeven waarvoor hij niets beters heeft, laat hij weg. -/
theorem art1_19a_aanvullen {A : Type} (a b : A) : art1_19a_gegeven (some a) (some b) false = some a ∧ art1_19a_gegeven (some a) (some b) true = some b ∧
    art1_19a_gegeven none (some b) false = some b ∧ art1_19a_gegeven (some a) none false = some a ∧ art1_19a_gegeven (some a) none true = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Het bevel van het openbaar ministerie en de verklaring van de arts (art. 1:19b en 1:19e lid 11 en 12) -/

/-- Art. 1:19e lid 11: wie de verklaring opmaakt dat het kind uit de opgegeven moeder is geboren. -/
@[artikel "1:19e" 11]
inductive Verklaringgever where
  /-- De arts of verloskundige die bij de geboorte was. -/
  | hulpverlenerBijGeboorte
  /-- Een arts of verloskundige die haar "nadien" opmaakt. -/
  | hulpverlenerNadien
  | ander
  deriving DecidableEq, Repr

/-- Lid 11: van wie de ambtenaar de verklaring kan vragen. Alleen als er geen arts of verloskundige bij de geboorte was, volstaat een verklaring van nadien. -/
@[artikel "1:19e" 11]
def art1_19e_lid11_van (hulpverlenerWasErbij : Bool) : Verklaringgever := if hulpverlenerWasErbij then .hulpverlenerBijGeboorte else .hulpverlenerNadien

/-- Hoe het staat met die verklaring. -/
@[artikel "1:19e" 11, artikel "1:19e" 12]
inductive Moederverklaring where
  /-- De ambtenaar "kan" haar vragen, maar hoeft niet. -/
  | nietGevraagd
  | nietOvergelegd
  /-- `moederOnbekend`: er staat in dat de identiteit van de moeder onbekend is. -/
  | overgelegd (door : Verklaringgever) (moederOnbekend : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:19e lid 12: is art. 1:19b van toepassing omdat aan het verzoek "geen gevolg" is gegeven of de verklaring zegt dat de moeder onbekend is? Een verklaring van een ander dan lid 11 noemt,
geeft geen gevolg aan het verzoek. -/
@[artikel "1:19e" 11, artikel "1:19e" 12]
def Moederverklaring.naarArt1_19b (hulpverlenerWasErbij : Bool) : Moederverklaring → Bool
  | .nietGevraagd => false
  | .nietOvergelegd => true
  | .overgelegd door onbekend => onbekend || door != art1_19e_lid11_van hulpverlenerWasErbij

/-- Een punt van de geboorteakte waarover art. 1:19b gaat. -/
@[artikel "1:19b"]
inductive Geboortepunt where
  | plaats
  | dag
  /-- De naam van de moeder uit wie het kind is geboren, met haar voornamen. -/
  | naamMoeder
  deriving DecidableEq, Repr

/-- Wat de ambtenaar van de geboorte weet. -/
@[artikel "1:19b"]
structure Geboortekennis where
  plaats : Geboorteplaats
  dagBekend : Bool := true
  naamMoederBekend : Bool := true
  hulpverlenerWasErbij : Bool := true
  verklaring : Moederverklaring := .nietGevraagd
  deriving DecidableEq, Repr

/-- Art. 1:19b en 1:19e lid 12: de punten waarvoor de akte wordt opgemaakt "krachtens een bevel en overeenkomstig de aanwijzingen van het openbaar ministerie". Alleen "ten aanzien van deze punten"; leeg:
geen bevel nodig. -/
@[artikel "1:19b", artikel "1:19e" 12]
def Geboortekennis.bevelpunten (k : Geboortekennis) : List Geboortepunt :=
  (match k.plaats with | .onbekend _ => [.plaats] | _ => []) ++ (if k.dagBekend then [] else [.dag]) ++
    (if k.naamMoederBekend && !k.verklaring.naarArt1_19b k.hulpverlenerWasErbij then [] else [.naamMoeder])

/-- **Weet alleen de arts wie de moeder is en zegt hij het niet, dan beslist het openbaar ministerie over de moeder, en over niets anders.** Een verklaring van nadien helpt niet als er een arts
bij de geboorte was; was die er niet, dan wel. -/
theorem art1_19b_alleenDezePunten (n : String) :
    let k : Geboortekennis := { plaats := .gemeente n }
    k.bevelpunten = [] ∧ { k with verklaring := .nietOvergelegd }.bevelpunten = [.naamMoeder] ∧
      { k with verklaring := .overgelegd .hulpverlenerBijGeboorte true }.bevelpunten = [.naamMoeder] ∧ { k with verklaring := .overgelegd .hulpverlenerBijGeboorte false }.bevelpunten = [] ∧
      { k with verklaring := .overgelegd .hulpverlenerNadien false }.bevelpunten = [.naamMoeder] ∧
      { k with verklaring := .overgelegd .hulpverlenerNadien false, hulpverlenerWasErbij := false }.bevelpunten = [] ∧
      { k with plaats := .onbekend n, dagBekend := false }.bevelpunten = [.plaats, .dag] := by
  simp [Geboortekennis.bevelpunten, Moederverklaring.naarArt1_19b, art1_19e_lid11_van]

/-! ## Geslacht (art. 1:19d) -/

/-- De vermelding van het geslacht in de geboorteakte. -/
@[artikel "1:19d" 1, artikel "1:19d" 3]
inductive Geslachtsvermelding where
  | man
  | vrouw
  /-- "dat het geslacht van het kind niet is kunnen worden vastgesteld" -/
  | nietVastgesteld
  deriving DecidableEq, Repr

/-- Art. 1:19d lid 1: de vermelding in de eerste akte. -/
@[artikel "1:19d" 1]
def art1_19d_eersteAkte (twijfelachtig : Bool) (opgegeven : Geslachtsvermelding) : Geslachtsvermelding := if twijfelachtig then .nietVastgesteld else opgegeven

/-- Lid 2: de uiterste dag voor de nieuwe akte: drie maanden na de geboorte, of als het kind "binnen die termijn" overlijdt, de dag waarop dat overlijden wordt aangegeven. `overlijden`: de dag van
overlijden en die van de aangifte, als die al is gedaan. `none`: de aangifte van het overlijden moet nog komen. -/
@[artikel "1:19d" 2]
def art1_19d_uiterlijk (geboren : Dag) (overlijden : Option (Dag × Option Dag)) : Option Dag :=
  (einddag geboren (.maanden 3)).bind fun e =>
    match overlijden with
    | some (overleden, aangifte) => if overleden ≤ e then aangifte else some e
    | none => some e

/-- Lid 2 en 3: het geslacht in de nieuwe akte. Zij volgt de medische verklaring die binnen de termijn is overgelegd (`verklaring`: de dag en wat zij zegt). Komt die er niet op tijd, of stelt zij niets
vast, dan vermeldt ook de nieuwe akte dat het geslacht niet is kunnen worden vastgesteld. -/
@[artikel "1:19d" 2, artikel "1:19d" 3]
def art1_19d_nieuweAkte (geboren : Dag) (overlijden : Option (Dag × Option Dag)) (verklaring : Option (Dag × Geslachtsvermelding)) : Geslachtsvermelding :=
  match verklaring with
  | some (dag, g) => if (art1_19d_uiterlijk geboren overlijden).all (decide <| dag ≤ ·) then g else .nietVastgesteld
  | none => .nietVastgesteld

/-- De geboorteakten van een kind van wie het geslacht twijfelachtig is. -/
@[artikel "1:19d" 1, artikel "1:19d" 2]
structure Geslachtsakten where
  geldend : Geslachtsvermelding
  doorgehaald : Option Geslachtsvermelding := none
  deriving DecidableEq, Repr

/-- Lid 1 en 2: `nieuw` is de vermelding in de nieuwe akte, als die er al is; zij komt er alleen na twijfel en "onder doorhaling" van de eerste akte. -/
@[artikel "1:19d" 1, artikel "1:19d" 2]
def art1_19d_akten (twijfelachtig : Bool) (opgegeven : Geslachtsvermelding) (nieuw : Option Geslachtsvermelding) : Geslachtsakten :=
  let eerste := art1_19d_eersteAkte twijfelachtig opgegeven
  match twijfelachtig, nieuw with
  | true, some n => { geldend := n, doorgehaald := some eerste }
  | _, _ => { geldend := eerste }

/-- **De open vermelding is geen tussenstand maar een mogelijke eindstand.** Zonder medische verklaring, of met een die niets vaststelt, komt er een nieuwe akte met dezelfde vermelding; de eerste wordt
toch doorgehaald. -/
theorem art1_19d_blijvend (geboren dag : Dag) (o : Option (Dag × Option Dag)) (g : Geslachtsvermelding) (v : Option (Dag × Geslachtsvermelding))
    (h : v = none ∨ v = some (dag, .nietVastgesteld)) :
    art1_19d_akten true g (some (art1_19d_nieuweAkte geboren o v)) = { geldend := .nietVastgesteld, doorgehaald := some .nietVastgesteld } := by
  rcases h with rfl | rfl <;> simp [art1_19d_akten, art1_19d_eersteAkte, art1_19d_nieuweAkte]

/-- **Een verklaring na vijf maanden komt te laat voor deze akte**, een van de laatste dag niet. Geboren op 1 maart 2024: de termijn loopt tot en met maandag 3 juni. -/
theorem art1_19d_teLaat :
    let geboren := Datum.nr ⟨2024, 3, 1⟩
    art1_19d_nieuweAkte geboren none (some (Datum.nr ⟨2024, 8, 1⟩, .vrouw)) = .nietVastgesteld ∧ art1_19d_nieuweAkte geboren none (some (Datum.nr ⟨2024, 6, 3⟩, .vrouw)) = .vrouw ∧
      art1_19d_nieuweAkte geboren none (some (Datum.nr ⟨2024, 6, 4⟩, .vrouw)) = .nietVastgesteld := by decide +kernel

/-- **Sterft het kind binnen de drie maanden, dan telt de dag waarop dat wordt aangegeven, ook als die later valt**; sterft het daarna, dan niet. -/
theorem art1_19d_overleden :
    let geboren := Datum.nr ⟨2024, 3, 1⟩
    let aangifte := Datum.nr ⟨2024, 6, 5⟩
    art1_19d_uiterlijk geboren (some (Datum.nr ⟨2024, 5, 31⟩, some aangifte)) = some aangifte ∧
      art1_19d_uiterlijk geboren (some (Datum.nr ⟨2024, 3, 10⟩, some (Datum.nr ⟨2024, 3, 12⟩))) = some (Datum.nr ⟨2024, 3, 12⟩) ∧
      art1_19d_uiterlijk geboren (some (Datum.nr ⟨2024, 6, 4⟩, some aangifte)) = some (Datum.nr ⟨2024, 6, 3⟩) ∧
      art1_19d_uiterlijk geboren (some (Datum.nr ⟨2024, 6, 3⟩, some aangifte)) = some aangifte := by decide +kernel

/-- **Is het kind binnen de drie maanden overleden en is dat nog niet aangegeven, dan is geen medische verklaring te laat**: de termijn loopt nog. -/
theorem art1_19d_nogNietAangegeven (geboren overleden dag : Dag) (g : Geslachtsvermelding) (h : art1_19d_uiterlijk geboren (some (overleden, none)) = none) :
    art1_19d_nieuweAkte geboren (some (overleden, none)) (some (dag, g)) = g ∧ art1_19d_uiterlijk (Datum.nr ⟨2024, 3, 1⟩) (some (Datum.nr ⟨2024, 3, 10⟩, none)) = none := by
  exact ⟨by simp [art1_19d_nieuweAkte, h], by decide +kernel⟩

/-! ## Aangifte van geboorte (art. 1:19e) -/

/-- Wie aangifte kan doen. Het zijn hoedanigheden: iemand kan er meer dan één hebben. -/
@[artikel "1:19e" 2, artikel "1:19e" 3, artikel "1:19e" 4, artikel "1:19e" 6]
inductive Geboorteaangever where
  | barendeMoeder
  /-- De vader, of de moeder uit wie het kind niet is geboren. -/
  | andereOuder
  | aanwezigeBijGeboorte
  /-- De bewoner van het huis, of het hoofd van de inrichting of zijn bij onderhandse akte aangewezen ondergeschikte. -/
  | bewonerOfHoofd
  /-- Door of vanwege de burgemeester. -/
  | burgemeester
  deriving DecidableEq, Repr

/-- Hoe het met een mogelijke aangever staat. -/
@[artikel "1:19e" 4, artikel "1:19e" 6]
inductive Aangeverstatus where
  /-- Hij is er, kan aangifte doen en laat dat niet na. -/
  | beschikbaar
  | ontbreekt
  | verhinderd
  /-- Hij kan aangifte doen, maar laat het na. -/
  | laatNa
  deriving DecidableEq, Repr

/-- Lid 4 en 5: "ontbreekt of verhinderd is". Wie het nalaat, valt daar niet onder. -/
@[artikel "1:19e" 4, artikel "1:19e" 5]
def Aangeverstatus.valtWeg : Aangeverstatus → Bool
  | .ontbreekt | .verhinderd => true
  | _ => false

/-- Wie er bij een geboorte in beeld zijn. Voor een geboorte op een zeereis of internationale vlucht van art. 1:19a lid 2 zijn de regels hieronder niet bedoeld (gekozen lezing). -/
@[artikel "1:19e" 2, artikel "1:19e" 3, artikel "1:19e" 4]
structure Aangeversituatie where
  barendeMoeder : Aangeverstatus
  andereOuder : Aangeverstatus
  /-- "Ieder die bij het ter wereld komen van het kind tegenwoordig is geweest", buiten de ouders. -/
  aanwezigen : List Aangeverstatus
  bewonerOfHoofd : Aangeverstatus
  deriving DecidableEq, Repr

/-- Art. 1:19e lid 3–5: wie tot aangifte verplicht is. De andere ouder altijd; valt hij weg, dan ook ieder die erbij was; vallen ook die allemaal weg, dan ook de bewoner of het hoofd. -/
@[artikel "1:19e" 3, artikel "1:19e" 4, artikel "1:19e" 5]
def Aangeversituatie.verplicht (s : Aangeversituatie) : Geboorteaangever → Bool
  | .andereOuder => s.andereOuder != .ontbreekt
  | .aanwezigeBijGeboorte => s.andereOuder.valtWeg && s.aanwezigen.any (· != .ontbreekt)
  | .bewonerOfHoofd => s.andereOuder.valtWeg && s.aanwezigen.all (·.valtWeg) && s.bewonerOfHoofd != .ontbreekt
  | .barendeMoeder | .burgemeester => false

/-- Is er in deze hoedanigheid iemand die de aangifte kan doen en dat niet nalaat? -/
@[artikel "1:19e" 6]
def Aangeversituatie.beschikbaar (s : Aangeversituatie) : Geboorteaangever → Bool
  | .barendeMoeder => s.barendeMoeder == .beschikbaar
  | .andereOuder => s.andereOuder == .beschikbaar
  | .aanwezigeBijGeboorte => s.aanwezigen.contains .beschikbaar
  | .bewonerOfHoofd => s.bewonerOfHoofd == .beschikbaar
  | .burgemeester => false

/-- Art. 1:19e lid 6: "Wanneer tot de aangifte bevoegde of verplichte personen ontbreken of nalaten de aangifte te doen, geschiedt deze door of vanwege de burgemeester". Wie verhinderd is, doet haar
evenmin. -/
@[artikel "1:19e" 6]
def Aangeversituatie.burgemeesterDoetHet (s : Aangeversituatie) : Bool :=
  !([.barendeMoeder, .andereOuder, .aanwezigeBijGeboorte, .bewonerOfHoofd] : List Geboorteaangever).any fun a => (a == .barendeMoeder || s.verplicht a) && s.beschikbaar a

/-- **De burgemeester komt alleen als niemand die aangifte mag doen, dat ook kan en doet**; op hem hoeft hij zelf niet te wachten. Ook de moeder uit wie het kind is geboren telt mee: zij mag
het, al is zij het niet verplicht. -/
theorem art1_19e_lid6_sluitstuk (s : Aangeversituatie) (a : Geboorteaangever) (h : s.burgemeesterDoetHet = true) :
    ((a == .barendeMoeder || s.verplicht a) && s.beschikbaar a) = false ∧ s.beschikbaar .burgemeester = false := by
  refine ⟨?_, rfl⟩
  simp only [Aangeversituatie.burgemeesterDoetHet, Bool.not_eq_true', List.any_cons, List.any_nil, Bool.or_eq_false_iff] at h
  cases a <;> simp_all [Aangeversituatie.beschikbaar, Aangeversituatie.verplicht]
  exact h.2.2.1

/-- **Is de vader verhinderd, dan moet de verloskundige die erbij was het doen, ook als een ander die erbij was ontbreekt; zijn zij allemaal weg, dan de bewoner, en laat die het na, dan de burgemeester.** Een
bewoner die er niet is, is ook niet verplicht. -/
theorem art1_19e_lid4_trap :
    let s (aanwezigen : List Aangeverstatus) (bewoner : Aangeverstatus) : Aangeversituatie := ⟨.verhinderd, .verhinderd, aanwezigen, bewoner⟩
    (s [.ontbreekt, .beschikbaar] .beschikbaar).verplicht .aanwezigeBijGeboorte = true ∧ (s [.ontbreekt, .beschikbaar] .beschikbaar).verplicht .bewonerOfHoofd = false ∧
      (s [.ontbreekt] .beschikbaar).verplicht .aanwezigeBijGeboorte = false ∧ (s [.ontbreekt] .beschikbaar).verplicht .bewonerOfHoofd = true ∧
      (s [.ontbreekt] .beschikbaar).burgemeesterDoetHet = false ∧ (s [.ontbreekt] .laatNa).burgemeesterDoetHet = true ∧ (s [.ontbreekt] .ontbreekt).verplicht .bewonerOfHoofd = false := by decide

/-- Art. 1:19e lid 6: van welke gemeente de burgemeester de aangifte doet: die "alwaar de geboorteakte moet worden opgemaakt". `none`: hij hoeft het niet te doen, of er is geen aangifte omdat de akte
op het afschrift van de gezagvoerder steunt (art. 1:19a lid 2, gekozen lezing als bij `art1_19h_aangever`). Is het kind overleden voordat de geboorte is aangegeven, dan geldt art. 1:19e niet; zie
`Pasgeborene.burgemeesterVanGeboorteakte`. -/
@[artikel "1:19e" 6, artikel "1:19a" 2]
def Aangeversituatie.burgemeesterVan (s : Aangeversituatie) (p : Geboorteplaats) : Option String :=
  if s.burgemeesterDoetHet && p != .zeeOfInternationaleVlucht then some p.gemeenteVanAkte else none

/-- **Meldt niemand een kind dat in de trein is geboren, dan doet de burgemeester van de gemeente waar het de trein verlaat dat.** Voor een vondeling is het die van de vindplaats. -/
theorem art1_19e_lid6_gemeente (n : String) (s : Aangeversituatie) (h : s.burgemeesterDoetHet = true) :
    s.burgemeesterVan (.onderwegInNederland n) = some n ∧ s.burgemeesterVan (.onbekend n) = some n ∧ s.burgemeesterVan .zeeOfInternationaleVlucht = none ∧
      { s with barendeMoeder := .beschikbaar }.burgemeesterVan (.gemeente n) = none := by
  have hm : { s with barendeMoeder := .beschikbaar }.burgemeesterDoetHet = false := by simp [Aangeversituatie.burgemeesterDoetHet, Aangeversituatie.beschikbaar]
  simp [Aangeversituatie.burgemeesterVan, h, hm, Geboorteplaats.gemeenteVanAkte]

/-- Art. 1:19e lid 2–6: wie in persoon aangifte kan doen: de moeder uit wie het kind is geboren (lid 2), wie verplicht is, en zo nodig de burgemeester. -/
@[artikel "1:19e" 2, artikel "1:19e" 3, artikel "1:19e" 4, artikel "1:19e" 5, artikel "1:19e" 6]
def Aangeversituatie.magInPersoon (s : Aangeversituatie) : Geboorteaangever → Bool
  | .barendeMoeder => true
  | .burgemeester => s.burgemeesterDoetHet
  | a => s.verplicht a

/-- **De vrouw die is bevallen mag aangifte doen, maar hoeft het als moeder nooit.** Of zij het als bewoner van het huis moet (lid 4 onder b), laat de tekst open. -/
theorem art1_19e_moederBevoegd (s : Aangeversituatie) : s.magInPersoon .barendeMoeder = true ∧ s.verplicht .barendeMoeder = false := ⟨rfl, rfl⟩

/-- **Kan de vader aangifte doen, dan kunnen de verloskundige en de huisbaas het niet.** -/
theorem art1_19e_volgorde (s : Aangeversituatie) (h : s.andereOuder.valtWeg = false) :
    s.magInPersoon .aanwezigeBijGeboorte = false ∧ s.magInPersoon .bewonerOfHoofd = false ∧ s.magInPersoon .andereOuder = true := by
  cases ho : s.andereOuder <;> simp_all [Aangeversituatie.magInPersoon, Aangeversituatie.verplicht, Aangeverstatus.valtWeg]

/-- **De bewoner komt pas aan de beurt als ook iedereen die erbij was is weggevallen** (lid 5). -/
theorem art1_19e_lid5_bewoner (s : Aangeversituatie) (h : s.magInPersoon .bewonerOfHoofd = true) : ∀ a ∈ s.aanwezigen, a.valtWeg = true := by
  simp only [Aangeversituatie.magInPersoon, Aangeversituatie.verplicht, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2

/-- **Laat de vader het na, dan schuift de plicht niet door naar wie erbij was, maar komt de burgemeester** (lid 4 en 6), tenzij de moeder het zelf doet. Is alleen zij er, dan komt de burgemeester
er dus niet aan te pas. -/
theorem art1_19e_lid6_nalaten (s : Aangeversituatie) :
    let n := { s with andereOuder := .laatNa }
    n.burgemeesterDoetHet = (s.barendeMoeder != .beschikbaar) ∧ n.magInPersoon .aanwezigeBijGeboorte = false ∧
      { s with barendeMoeder := .beschikbaar }.burgemeesterDoetHet = false ∧
      (⟨.verhinderd, .ontbreekt, [], .ontbreekt⟩ : Aangeversituatie).burgemeesterDoetHet = true := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · cases h : s.barendeMoeder <;> simp [Aangeversituatie.burgemeesterDoetHet, Aangeversituatie.verplicht, Aangeversituatie.beschikbaar, Aangeverstatus.valtWeg] <;> rfl
  · simp [Aangeversituatie.magInPersoon, Aangeversituatie.verplicht, Aangeverstatus.valtWeg]
  · simp [Aangeversituatie.burgemeesterDoetHet, Aangeversituatie.beschikbaar]

/-- Art. 1:19e lid 9: wat de aangever opgeeft. -/
@[artikel "1:19e" 9]
inductive Geboortegegeven where
  /-- Onder a. -/
  | dagPlaatsTijdstip
  /-- Onder b. -/
  | geslacht
  /-- Onder c. -/
  | voornamen
  /-- Onder d: geslachtsnaam, voornamen, geboortedag, woonplaats en woonadres van de moeder die is bevallen. -/
  | gegevensMoeder
  /-- Onder e: "zo mogelijk". -/
  | bsnMoeder
  deriving DecidableEq, Repr

/-- Art. 1:19e lid 9: zijn alle gegevens verstrekt? Het burgerservicenummer van de moeder alleen "zo mogelijk": dus wel als de aangever het kan geven (`bsnMogelijk`). -/
@[artikel "1:19e" 9]
def art1_19e_lid9_volledig (bsnMogelijk : Bool) (verstrekt : List Geboortegegeven) : Bool :=
  ([.dagPlaatsTijdstip, .geslacht, .voornamen, .gegevensMoeder] : List Geboortegegeven).all verstrekt.contains && (!bsnMogelijk || verstrekt.contains .bsnMoeder)

/-- **Wie het burgerservicenummer van de moeder kent, moet het geven; wie het niet kent, kan toch aangifte doen.** De voornamen horen er altijd bij. -/
theorem art1_19e_lid9_bsn :
    let vier : List Geboortegegeven := [.dagPlaatsTijdstip, .geslacht, .voornamen, .gegevensMoeder]
    art1_19e_lid9_volledig false vier = true ∧ art1_19e_lid9_volledig true vier = false ∧ art1_19e_lid9_volledig true (.bsnMoeder :: vier) = true ∧
      art1_19e_lid9_volledig false [.dagPlaatsTijdstip, .geslacht, .gegevensMoeder] = false := by decide

/-- Art. 1:19e lid 10: een elektronische aangifte. -/
@[artikel "1:19e" 1, artikel "1:19e" 10]
structure ElektronischeAangifte where
  /-- "Als deze weg is geopend" (lid 1). -/
  wegOpen : Bool
  bsnMoeder : Bool
  /-- Het burgerservicenummer van de vader, of van de moeder uit wie het kind niet is geboren (lid 13). -/
  bsnAndereOuder : Bool
  /-- De gegevens die de betrokken arts of verloskundige als juist heeft bevestigd. -/
  bevestigd : List Geboortegegeven
  deriving DecidableEq, Repr

/-- Art. 1:19e lid 1, 10 en 13: kan deze aangever het elektronisch? "Uitsluitend" de ouders. De moeder die is bevallen geeft haar eigen nummer op, de andere ouder "zowel zijn burgerservicenummer als dat van de
moeder"; de arts bevestigt wat lid 9 onder a, b en d noemt. -/
@[artikel "1:19e" 1, artikel "1:19e" 10, artikel "1:19e" 13]
def ElektronischeAangifte.kan (e : ElektronischeAangifte) (a : Geboorteaangever) : Bool :=
  e.wegOpen && ([.dagPlaatsTijdstip, .geslacht, .gegevensMoeder] : List Geboortegegeven).all e.bevestigd.contains &&
    match a with
    | .barendeMoeder => e.bsnMoeder
    | .andereOuder => e.bsnMoeder && e.bsnAndereOuder
    | _ => false

/-- **De vader heeft online twee burgerservicenummers nodig, de moeder één**; de voornamen hoeft de arts niet te bevestigen. -/
theorem art1_19e_lid10_nummers :
    let e : ElektronischeAangifte := ⟨true, true, false, [.dagPlaatsTijdstip, .geslacht, .gegevensMoeder]⟩
    e.kan .barendeMoeder = true ∧ e.kan .andereOuder = false ∧ { e with bsnAndereOuder := true }.kan .andereOuder = true ∧
      { e with bsnMoeder := false, bsnAndereOuder := true }.kan .andereOuder = false ∧ { e with bevestigd := [.dagPlaatsTijdstip, .geslacht] }.kan .barendeMoeder = false ∧
      { e with bsnAndereOuder := true }.kan .bewonerOfHoofd = false ∧ { e with wegOpen := false }.kan .barendeMoeder = false := by decide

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

/-- **Wie op maandag bevalt, heeft tot en met donderdag; een aangifte op vrijdag meldt de ambtenaar aan het openbaar ministerie.** -/
theorem art1_19e_maandag :
    (art1_19e_uiterlijk (Datum.nr ⟨2024, 2, 5⟩)).map Kalender.datumVan = some ⟨2024, 2, 8⟩ ∧ art1_19e_meldenAanOM (Datum.nr ⟨2024, 2, 5⟩) (Datum.nr ⟨2024, 2, 8⟩) = false ∧
      art1_19e_meldenAanOM (Datum.nr ⟨2024, 2, 5⟩) (Datum.nr ⟨2024, 2, 9⟩) = true := by decide +kernel

/-- Art. 1:19e lid 8 en 1:19h lid 3: de ambtenaar stelt vast wie de aangever is met een identiteitsbewijs, of op een andere wijze die een algemene maatregel van bestuur bepaalt. -/
@[artikel "1:19e" 8, artikel "1:19h" 3]
def art1_19e_identiteit (d : WetOpDeIdentificatieplicht.Document) (andereWijzeVolgensAmvb : Bool) : Bool :=
  WetOpDeIdentificatieplicht.art1_identiteitsbewijs d || andereWijzeVolgensAmvb

/-! ## Overlijden (art. 1:19h en 1:19i) -/

/-- Wie een overlijden aangeeft. -/
@[artikel "1:19h" 1, artikel "1:19h" 2, artikel "1:19h" 5, artikel "1:19h" 6]
inductive Overlijdensaangever where
  /-- Wie er uit eigen wetenschap van weet. -/
  | uitEigenWetenschap
  /-- Wie in de lijkbezorging voorziet, gemachtigd door iemand die het uit eigen wetenschap weet. -/
  | gemachtigde
  /-- Door of vanwege de burgemeester. -/
  | burgemeester
  | hulpofficierVanJustitie
  deriving DecidableEq, Repr

/-- Art. 1:19h lid 2: iemand die door een ander tot de aangifte is gemachtigd. -/
@[artikel "1:19h" 2]
structure Lijkmachtiging where
  /-- Hij voorziet in de lijkbezorging, zoals de uitvaartondernemer. -/
  voorzietInLijkbezorging : Bool
  /-- De machtiging komt van iemand die uit eigen wetenschap van het overlijden weet. -/
  doorKenner : Bool
  /-- Hij doet de aangifte binnen de termijn van art. 16 van de Wet op de lijkbezorging. -/
  tijdig : Bool
  deriving DecidableEq, Repr

@[artikel "1:19h" 2]
def Lijkmachtiging.geldig (m : Lijkmachtiging) : Bool := m.voorzietInLijkbezorging && m.doorKenner && m.tijdig

/-- Art. 1:19h: wie de aangifte doet. In de gevallen van art. 1:19f lid 2 en 3 de hulpofficier van justitie (lid 6); blijft aangifte uit binnen de termijn van de Wet op de lijkbezorging, dan de
burgemeester (lid 5). `none`: er is geen aangifte, omdat er geen akte is, of omdat de akte na een zeereis of internationale vlucht op het afschrift van de gezagvoerder steunt (art. 1:19g lid 2). Dat
laatste is een gekozen lezing: art. 1:19h maakt die uitzondering niet zelf. -/
@[artikel "1:19h" 1, artikel "1:19h" 2, artikel "1:19h" 5, artikel "1:19h" 6, artikel "1:19g" 2]
def art1_19h_aangever (s : Sterfgeval) (kennerDoetTijdigAangifte : Bool) (machtiging : Option Lijkmachtiging) : Option Overlijdensaangever :=
  if s.gevondenLijk || s.vanInstallatie then some .hulpofficierVanJustitie
  else if s.plaats == .zeeOfInternationaleVlucht true || s.gemeenteVanAkte.isNone then none
  else if kennerDoetTijdigAangifte then some .uitEigenWetenschap
  else if machtiging.any (·.geldig) then some .gemachtigde else some .burgemeester

vereist WetOpDeLijkbezorging art "16" voor art1_19h_aangever omdat "art. 1:19h lid 2 en 5: de termijn voor begraving of crematie"

/-- **Staat de dag van overlijden niet vast, dan doet de hulpofficier van justitie de aangifte, ook al weet de familie waar het gebeurde** (lid 6). Na een overlijden op een zeereis doet niemand aangifte: van een schip dat in Nederland is geregistreerd krijgt Den Haag een afschrift uit het journaal (gekozen lezing), en voor een ander
schip wijst de wet geen gemeente aan die een akte opmaakt (art. 1:19g lid 2). -/
theorem art1_19h_lid6 (n : String) (k nl : Bool) (m : Option Lijkmachtiging) :
    art1_19h_aangever { plaats := .gemeente n, dagBekend := false, lijkIn := some n } k m = some .hulpofficierVanJustitie ∧
      art1_19h_aangever { plaats := .installatieOpZee, lijkIn := some n } k m = some .hulpofficierVanJustitie ∧
      art1_19h_aangever { plaats := .gemeente n } true m = some .uitEigenWetenschap ∧ art1_19h_aangever { plaats := .zeeOfInternationaleVlucht nl } k m = none := by
  cases nl <;> simp [art1_19h_aangever, Sterfgeval.gevondenLijk, Sterfgeval.vanInstallatie, Sterfgeval.gemeenteVanAkte]

/-- **Sterft iemand op een bekende dag in Utrecht en wordt zijn lijk in Zandvoort gevonden, dan blijft het een gewoon sterfgeval in Utrecht**, dat de familie aangeeft. Wordt het lijk na een ongeval op een
installatie op zee nooit aan land gebracht, dan is er geen akte en ook geen aangifte (art. 1:19f lid 2 en 3). -/
theorem art1_19f_gewoonSterfgeval (n g : String) (k : Bool) (m : Option Lijkmachtiging) :
    let s : Sterfgeval := { plaats := .gemeente n, lijkIn := some g }
    s.gemeenteVanAkte = some n ∧ art1_19h_aangever s true m = some .uitEigenWetenschap ∧ art1_19h_aangever { plaats := .installatieOpZee } k m = none := by
  simp [art1_19h_aangever, Sterfgeval.gevondenLijk, Sterfgeval.vanInstallatie, Sterfgeval.gemeenteVanAkte]

/-- Art. 1:19h lid 5: van welke gemeente de burgemeester de aangifte doet: die "alwaar de akte van overlijden moet worden opgemaakt". `none`: hij hoeft het niet te doen. -/
@[artikel "1:19h" 5]
def Sterfgeval.burgemeesterVan (s : Sterfgeval) (kennerDoetTijdigAangifte : Bool) (machtiging : Option Lijkmachtiging) : Option String :=
  if art1_19h_aangever s kennerDoetTijdigAangifte machtiging == some .burgemeester then s.gemeenteVanAkte else none

/-- **Is het aan de burgemeester, dan is er altijd een gemeente aangewezen**, en bij een overlijden in de trein is dat die waar het lijk de trein verlaat. -/
theorem art1_19h_lid5_gemeente (s : Sterfgeval) (k : Bool) (m : Option Lijkmachtiging) (n : String) :
    (art1_19h_aangever s k m = some .burgemeester ↔ (s.burgemeesterVan k m).isSome = true) ∧
      ({ plaats := .onderwegInNederland n } : Sterfgeval).burgemeesterVan false none = some n ∧ ({ plaats := .gemeente n } : Sterfgeval).burgemeesterVan true none = none := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Sterfgeval.burgemeesterVan
    by_cases h : art1_19h_aangever s k m = some .burgemeester
    · have hg : s.gemeenteVanAkte.isSome = true := by
        cases g : s.gemeenteVanAkte with
        | some _ => rfl
        | none => unfold art1_19h_aangever at h; split at h <;> simp [g] at h
      simp [h, hg]
    · simp [h]
  · simp [Sterfgeval.burgemeesterVan, art1_19h_aangever, Sterfgeval.gevondenLijk, Sterfgeval.vanInstallatie, Sterfgeval.gemeenteVanAkte]
  · simp [Sterfgeval.burgemeesterVan, art1_19h_aangever, Sterfgeval.gevondenLijk, Sterfgeval.vanInstallatie, Sterfgeval.gemeenteVanAkte]

/-- **De uitvaartondernemer kan alleen aangifte doen namens iemand die het uit eigen wetenschap weet**; anders is het aan de burgemeester. -/
theorem art1_19h_lid2_machtiging (n : String) :
    let door (m : Lijkmachtiging) := art1_19h_aangever { plaats := .gemeente n } false (some m)
    door ⟨true, true, true⟩ = some .gemachtigde ∧ door ⟨true, false, true⟩ = some .burgemeester ∧ door ⟨false, true, true⟩ = some .burgemeester ∧
      door ⟨true, true, false⟩ = some .burgemeester := by
  simp [art1_19h_aangever, Sterfgeval.gevondenLijk, Sterfgeval.vanInstallatie, Sterfgeval.gemeenteVanAkte, Lijkmachtiging.geldig]

/-- Art. 1:19h lid 2, tweede zin: "In dit geval kan de aangifte door de gemachtigde ook elektronisch worden gedaan, als deze weg is geopend." -/
@[artikel "1:19h" 2]
def Overlijdensaangever.elektronischMag (a : Overlijdensaangever) (wegOpen : Bool) : Bool := a == .gemachtigde && wegOpen

/-- **Een geboorte geven alleen de ouders online aan, een overlijden alleen de gemachtigde uitvaartverzorger.** Naaste familie moet voor een overlijden naar het loket. -/
theorem art1_19h_elektronisch (a : Overlijdensaangever) (w : Bool) (b : Geboorteaangever) (e : ElektronischeAangifte) :
    (a.elektronischMag w = true ↔ a = .gemachtigde ∧ w = true) ∧ (e.kan b = true → b = .barendeMoeder ∨ b = .andereOuder) := by
  constructor
  · simp [Overlijdensaangever.elektronischMag]
  · cases b <;> simp [ElektronischeAangifte.kan]

/-- Art. 1:19h lid 4: gegevens over de overledene. -/
@[artikel "1:19h" 4]
inductive Overlijdensgegeven where
  | naamEnGeslacht
  /-- Onder b, met de geboortedag: "voor zover bekend". -/
  | geboorteplaats
  | geboortedag
  | plaatsEnDagOverlijden
  /-- Onder c: "zo mogelijk". -/
  | tijdstip
  | burgerlijkeStaat
  | laatsteAdres
  deriving DecidableEq, Repr

/-- Lid 4: moet dit gegeven er altijd bij? -/
@[artikel "1:19h" 4]
def Overlijdensgegeven.altijd : Overlijdensgegeven → Bool
  | .geboorteplaats | .geboortedag | .tijdstip => false
  | _ => true

/-- Lid 4: heeft de aangever "ten minste" de vereiste gegevens verstrekt? Wat er "voor zover bekend" of "zo mogelijk" bij hoort, is nodig als hij het kan geven (`bekend`). -/
@[artikel "1:19h" 4]
def art1_19h_lid4_volledig (bekend verstrekt : List Overlijdensgegeven) : Bool :=
  ([.naamEnGeslacht, .geboorteplaats, .geboortedag, .plaatsEnDagOverlijden, .tijdstip, .burgerlijkeStaat, .laatsteAdres] : List Overlijdensgegeven).all fun g =>
    verstrekt.contains g || (!g.altijd && !bekend.contains g)

/-- **Is de geboortedag van de overledene bekend, dan moet de aangever hem noemen**, ook als de geboorteplaats onbekend is; is geen van beide bekend, dan kan de aangifte zonder. Zijn laatste adres hoort er altijd bij. -/
theorem art1_19h_lid4_voorZoverBekend :
    let vier : List Overlijdensgegeven := [.naamEnGeslacht, .plaatsEnDagOverlijden, .burgerlijkeStaat, .laatsteAdres]
    art1_19h_lid4_volledig [] vier = true ∧ art1_19h_lid4_volledig [.geboortedag] vier = false ∧ art1_19h_lid4_volledig [.geboortedag] (.geboortedag :: vier) = true ∧
      art1_19h_lid4_volledig [.tijdstip] vier = false ∧ art1_19h_lid4_volledig [] [.naamEnGeslacht, .plaatsEnDagOverlijden, .burgerlijkeStaat] = false := by decide

/-- De akten na een geboorte. -/
@[artikel "1:19i" 1, artikel "1:19i" 2]
inductive Standakte where
  | geboorte
  | overlijden
  /-- De akte van art. 1:19i lid 1, in het register van overlijden; ook een gekozen naam komt daarin (art. 1:5 lid 8). -/
  | levenloosGeboren
  deriving DecidableEq, Repr

/-- Welke akten er komen: van een levenloos geboren kind alleen die van art. 1:19i lid 1; van een levend geboren kind een geboorteakte (art. 1:19), en als het is overleden ook een akte van overlijden
(art. 1:19f lid 1), of de geboorte al was aangegeven of niet (art. 1:19i lid 2). -/
@[artikel "1:19i" 1, artikel "1:19i" 2, artikel "1:19" 1, artikel "1:19f" 1]
def art1_19i_akten (levend overleden : Bool) : List Standakte :=
  if !levend then [.levenloosGeboren] else .geboorte :: if overleden then [.overlijden] else []

/-- **Een kind dat één ademtocht leefde krijgt twee akten, een levenloos geboren kind precies één, en dat is geen geboorteakte.** -/
theorem art1_19i_verschil (o : Bool) : art1_19i_akten true true = [.geboorte, .overlijden] ∧ art1_19i_akten false o = [.levenloosGeboren] := ⟨rfl, rfl⟩

/-- Een pasgeboren kind. -/
@[artikel "1:19i" 1, artikel "1:19i" 2]
structure Pasgeborene where
  levend : Bool := true
  bevalling : Dag
  overleden : Option Dag := none
  /-- De geboorte was al aangegeven toen het kind overleed. -/
  alAangegeven : Bool := false
  deriving DecidableEq, Repr

@[artikel "1:19i" 1, artikel "1:19i" 2]
def Pasgeborene.akten (p : Pasgeborene) : List Standakte := art1_19i_akten p.levend p.overleden.isSome

/-- Art. 1:19i lid 2: overleden "binnen de in artikel 19e, zevende lid, bepaalde termijn (…) voordat aangifte van de geboorte is geschied". -/
@[artikel "1:19i" 2]
def Pasgeborene.overledenVoorAangifte (p : Pasgeborene) : Bool :=
  p.levend && !p.alAangegeven && p.overleden.any fun d => (art1_19e_uiterlijk p.bevalling).any (decide <| d ≤ ·)

/-- Welk artikel zegt wie een akte aangeeft. -/
@[artikel "1:19i" 3]
inductive Aangifteregel where
  | art1_19e
  | art1_19h
  deriving DecidableEq, Repr

/-- Art. 1:19i lid 3: in de gevallen van lid 1 en 2 geldt art. 1:19h voor de aangifte, en in dat van lid 2 "blijft artikel 19e buiten toepassing". `none`: die akte komt er niet. -/
@[artikel "1:19i" 3]
def Pasgeborene.aangifteVolgens (p : Pasgeborene) (akte : Standakte) : Option Aangifteregel :=
  if !p.akten.contains akte then none else if akte == .geboorte && !p.overledenVoorAangifte then some .art1_19e else some .art1_19h

/-- Iemand die aangifte komt doen, van een geboorte of van een overlijden. -/
@[artikel "1:19i" 3]
inductive Standaangever where
  | geboorte (a : Geboorteaangever)
  | overlijden (a : Overlijdensaangever)
  deriving DecidableEq, Repr

/-- Art. 1:19i lid 3, met art. 1:19e en 1:19h: kan deze aangever in persoon aangifte doen voor deze akte? `s`: wie er bij de geboorte in beeld zijn; `h`: wie volgens art. 1:19h de aangifte doet. -/
@[artikel "1:19i" 3, artikel "1:19e" 2, artikel "1:19h" 1]
def Pasgeborene.magAangeven (p : Pasgeborene) (s : Aangeversituatie) (h : Option Overlijdensaangever) (akte : Standakte) : Standaangever → Bool
  | .geboorte a => p.aangifteVolgens akte == some .art1_19e && s.magInPersoon a
  | .overlijden a => p.aangifteVolgens akte == some .art1_19h && h == some a

/-- **Sterft een kind voordat zijn geboorte is aangegeven, dan is de vader niet meer als vader verplicht**: wie uit eigen wetenschap van het overlijden weet, geeft ook de geboorte aan (lid 2 en 3). -/
theorem art1_19i_lid3 (p : Pasgeborene) (h : p.overledenVoorAangifte = true) (s : Aangeversituatie) (g : Geboorteaangever) :
    p.magAangeven s (some .uitEigenWetenschap) .geboorte (.geboorte g) = false ∧
      p.magAangeven s (some .uitEigenWetenschap) .geboorte (.overlijden .uitEigenWetenschap) = true := by
  have hl : p.levend = true := by simp [Pasgeborene.overledenVoorAangifte] at h; exact h.1.1
  simp [Pasgeborene.magAangeven, Pasgeborene.aangifteVolgens, Pasgeborene.akten, art1_19i_akten, hl, h]

/-- **Wie een overlijden komt aangeven, moet daarvoor de juiste zijn, en kan niet meteen de geboorte aangeven van een kind dat na de aangiftetermijn stierf.** Geeft de familie het aan, dan hoeft de
burgemeester het niet te doen. -/
theorem art1_19i_lid3_juisteAangever (p : Pasgeborene) (s : Aangeversituatie) (h : Option Overlijdensaangever) (a : Overlijdensaangever) (akte : Standakte) :
    (h ≠ some a → p.magAangeven s h akte (.overlijden a) = false) ∧ (p.overledenVoorAangifte = false → p.magAangeven s h .geboorte (.overlijden a) = false) := by
  exact ⟨fun n => by simp [Pasgeborene.magAangeven, n], fun n => by simp [Pasgeborene.magAangeven, Pasgeborene.aangifteVolgens, n]⟩

/-- Art. 1:19i lid 3, met art. 1:19e lid 6 en 1:19h lid 5: van welke gemeente de burgemeester de geboorte van dit kind aangeeft: altijd die waar de geboorteakte moet worden opgemaakt. In het geval van
lid 2 geldt art. 1:19h overeenkomstig: hij doet het als niemand die ervan weet tijdig aangifte doet, zelf of door een gemachtigde, en niet als dit sterfgeval er een is van art. 1:19f lid 2 of 3, want dan doet de hulpofficier van
justitie de aangifte (lid 6). `none`: hij hoeft het niet te doen, of er is geen aangifte. -/
@[artikel "1:19i" 3, artikel "1:19e" 6, artikel "1:19h" 5, artikel "1:19h" 6]
def Pasgeborene.burgemeesterVanGeboorteakte (p : Pasgeborene) (geborenIn : Geboorteplaats) (s : Aangeversituatie) (sterfgeval : Sterfgeval) (kennerDoetTijdigAangifte : Bool)
    (machtiging : Option Lijkmachtiging) : Option String :=
  if p.alAangegeven then none else match p.aangifteVolgens .geboorte with
  | some .art1_19e => s.burgemeesterVan geborenIn
  | some .art1_19h =>
    if sterfgeval.gevondenLijk || sterfgeval.vanInstallatie || kennerDoetTijdigAangifte || machtiging.any (·.geldig) || geborenIn == .zeeOfInternationaleVlucht then none else some geborenIn.gemeenteVanAkte
  | none => none

/-- **Een kind wordt in Utrecht geboren en sterft de volgende dag in Amersfoort, en niemand doet aangifte: dan geeft de burgemeester van Utrecht de geboorte aan en die van Amersfoort het overlijden.** Dat
de moeder de geboorte had kunnen aangeven, doet er dan niet meer toe. Leeft het kind nog, dan wel. Is de geboorte al aangegeven, dan hoeft geen burgemeester dat nog te doen. -/
theorem art1_19i_lid3_tweeGemeenten (s : Aangeversituatie) (h : s.barendeMoeder = .beschikbaar) :
    let p : Pasgeborene := { bevalling := Datum.nr ⟨2024, 2, 5⟩, overleden := some (Datum.nr ⟨2024, 2, 6⟩) }
    let sterf : Sterfgeval := { plaats := .gemeente "Amersfoort" }
    p.burgemeesterVanGeboorteakte (.gemeente "Utrecht") s sterf false none = some "Utrecht" ∧ sterf.burgemeesterVan false none = some "Amersfoort" ∧
      p.burgemeesterVanGeboorteakte (.gemeente "Utrecht") s sterf true none = none ∧ { p with overleden := none }.burgemeesterVanGeboorteakte (.gemeente "Utrecht") s sterf false none = none ∧
      p.burgemeesterVanGeboorteakte .zeeOfInternationaleVlucht s sterf false none = none ∧ ∀ (q : Pasgeborene) g t k m, { q with alAangegeven := true }.burgemeesterVanGeboorteakte g t sterf k m = none := by
  have a : ({ bevalling := Datum.nr ⟨2024, 2, 5⟩, overleden := some (Datum.nr ⟨2024, 2, 6⟩) } : Pasgeborene).aangifteVolgens .geboorte = some .art1_19h := by decide +kernel
  have b : ({ bevalling := Datum.nr ⟨2024, 2, 5⟩, overleden := none } : Pasgeborene).aangifteVolgens .geboorte = some .art1_19e := by decide +kernel
  have c : s.burgemeesterDoetHet = false := by simp [Aangeversituatie.burgemeesterDoetHet, Aangeversituatie.beschikbaar, h]
  refine ⟨?_, by decide, ?_, ?_, ?_, ?_⟩ <;> simp [Pasgeborene.burgemeesterVanGeboorteakte, Sterfgeval.gevondenLijk, Sterfgeval.vanInstallatie, a, b, c, Aangeversituatie.burgemeesterVan, Geboorteplaats.gemeenteVanAkte]

/-- **Stierf een kind binnen de aangiftetermijn voordat de geboorte was aangegeven, en doet de hulpofficier van justitie de aangifte van het overlijden, dan doet hij ook die van de geboorte, en geen burgemeester**, zoals bij een baby die dood is gevonden terwijl niet vaststaat waar hij stierf. -/
theorem art1_19i_lid3_hulpofficier (p : Pasgeborene) (g : Geboorteplaats) (s : Aangeversituatie) (sterf : Sterfgeval) (k : Bool) (m : Option Lijkmachtiging) (h : p.overledenVoorAangifte = true)
    (o : art1_19h_aangever sterf k m = some .hulpofficierVanJustitie) :
    p.magAangeven s (art1_19h_aangever sterf k m) .geboorte (.overlijden .hulpofficierVanJustitie) = true ∧ p.burgemeesterVanGeboorteakte g s sterf k m = none := by
  have hl : p.levend = true := by simp [Pasgeborene.overledenVoorAangifte] at h; exact h.1.1
  have r : p.aangifteVolgens .geboorte = some .art1_19h := by simp [Pasgeborene.aangifteVolgens, Pasgeborene.akten, art1_19i_akten, hl, h]
  have v : (sterf.gevondenLijk || sterf.vanInstallatie) = true := by
    cases z : (sterf.gevondenLijk || sterf.vanInstallatie) with
    | true => rfl
    | false =>
      simp only [art1_19h_aangever, z] at o
      revert o; repeat' split
      all_goals simp_all
  refine ⟨by simp [Pasgeborene.magAangeven, r, o], ?_⟩
  simp only [Pasgeborene.burgemeesterVanGeboorteakte, r, v]
  simp

/-- Art. 1:19i lid 3 met lid 1 en 1:19h lid 5: van welke gemeente de burgemeester een levenloos geboren kind aangeeft als niemand dat tijdig doet. `terWereld`: waar en wanneer het kind levenloos ter wereld kwam. Gekozen lezing: de gemeente volgt
overeenkomstig uit art. 1:19f en 1:19g, want art. 1:19i noemt er geen en de akte komt "in het register van overlijden". Andere lezing: de gemeente van art. 1:19 en 1:19a, zoals bij een geboorte. `none`: hij hoeft het niet te doen, of er komt
geen akte van lid 1. -/
@[artikel "1:19i" 1, artikel "1:19i" 3, artikel "1:19h" 5]
def Pasgeborene.burgemeesterVanLevenlozeAkte (p : Pasgeborene) (terWereld : Sterfgeval) (kennerDoetTijdigAangifte : Bool) (machtiging : Option Lijkmachtiging) : Option String :=
  if p.aangifteVolgens .levenloosGeboren == some .art1_19h then terWereld.burgemeesterVan kennerDoetTijdigAangifte machtiging else none

/-- **Geeft niemand een kind aan dat in Utrecht levenloos is geboren, dan doet de burgemeester van Utrecht dat**, niet als geboorte maar in het register van overlijden. Doet de vader het tijdig, dan hoeft het niet, en bij een kind dat heeft geleefd
komt deze akte er niet. -/
theorem art1_19i_lid1_burgemeester (p : Pasgeborene) (g : Geboorteplaats) (s : Aangeversituatie) (h : p.levend = false) :
    let utrecht : Sterfgeval := { plaats := .gemeente "Utrecht" }
    p.burgemeesterVanLevenlozeAkte utrecht false none = some "Utrecht" ∧ p.burgemeesterVanLevenlozeAkte utrecht true none = none ∧
      p.burgemeesterVanGeboorteakte g s utrecht false none = none ∧ { p with levend := true }.burgemeesterVanLevenlozeAkte utrecht false none = none := by
  have u (k : Bool) : ({ plaats := .gemeente "Utrecht" } : Sterfgeval).burgemeesterVan k none = if k then none else some "Utrecht" := by cases k <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Pasgeborene.burgemeesterVanLevenlozeAkte, Pasgeborene.aangifteVolgens, Pasgeborene.akten, art1_19i_akten, h, u]
  · simp [Pasgeborene.burgemeesterVanLevenlozeAkte, u]
  · simp [Pasgeborene.burgemeesterVanGeboorteakte, Pasgeborene.aangifteVolgens, Pasgeborene.akten, art1_19i_akten, h]
  · cases p.overleden <;> simp [Pasgeborene.burgemeesterVanLevenlozeAkte, Pasgeborene.aangifteVolgens, Pasgeborene.akten, art1_19i_akten]

/-- **Sterft het kind op de laatste dag voor de aangifte, dan geldt lid 2 nog; een dag later niet meer.** Een kind dat leeft, valt er nooit onder. Geboren op maandag 5 februari 2024: de laatste dag is
donderdag. -/
theorem art1_19i_lid2_laatsteDag :
    let p (o : Option Datum) : Pasgeborene := { bevalling := Datum.nr ⟨2024, 2, 5⟩, overleden := o.map Datum.nr }
    (p (some ⟨2024, 2, 8⟩)).overledenVoorAangifte = true ∧ (p (some ⟨2024, 2, 9⟩)).overledenVoorAangifte = false ∧ (p none).overledenVoorAangifte = false := by decide +kernel

/-- **Sterft het kind op dag twee, dan geldt lid 2; sterft het op dag tien zonder dat de geboorte is aangegeven, dan niet, maar er komen evengoed twee akten.** Dan blijft art. 1:19e voor de geboorte gelden. -/
theorem art1_19i_dagTien :
    let p (d : Nat) : Pasgeborene := { bevalling := Datum.nr ⟨2024, 2, 5⟩, overleden := some (Datum.nr ⟨2024, 2, d⟩) }
    (p 7).overledenVoorAangifte = true ∧ (p 15).overledenVoorAangifte = false ∧ (p 15).akten = [.geboorte, .overlijden] ∧ { p 7 with alAangegeven := true }.overledenVoorAangifte = false ∧
      (p 7).aangifteVolgens .geboorte = some .art1_19h ∧ (p 15).aangifteVolgens .geboorte = some .art1_19e ∧ (p 15).aangifteVolgens .overlijden = some .art1_19h := by decide +kernel

/-- Art. 1:19i lid 4: "In het geval, bedoeld in het eerste lid," stuurt de ambtenaar zo spoedig mogelijk de gegevens op het formulier van de minister aan het Centraal Bureau voor de Statistiek. -/
@[artikel "1:19i" 4]
def Pasgeborene.gegevensAanCbs (p : Pasgeborene) : Bool := !p.levend

/-- **Het Centraal Bureau voor de Statistiek krijgt bericht als er een akte van een levenloos geboren kind is, en alleen dan.** -/
theorem art1_19i_lid4_cbs (p : Pasgeborene) : p.gegevensAanCbs = p.akten.contains .levenloosGeboren ∧
    (p.gegevensAanCbs = true → p.aangifteVolgens .levenloosGeboren = some .art1_19h) := by
  cases h : p.levend <;> cases h' : p.overleden <;> simp [Pasgeborene.gegevensAanCbs, Pasgeborene.akten, art1_19i_akten, Pasgeborene.aangifteVolgens, h, h']

/-! ## Attestatie de vita (art. 1:19k) -/

/-- Bij wie men terechtkan. -/
@[artikel "1:19k" 1, artikel "1:19k" 2, artikel "1:19k" 5]
inductive Attestatieinstantie where
  /-- De ambtenaar van de burgerlijke stand van deze gemeente. -/
  | ambtenaar (gemeente : String)
  /-- Een diplomatieke of consulaire autoriteit; `bevoegd`: "daartoe in Nederland bevoegd". -/
  | consulair (bevoegd : Bool)
  deriving DecidableEq, Repr

/-- Lid 2 en 5: de ambtenaar van de woonplaats, of de bevoegde diplomatieke of consulaire autoriteit. -/
@[artikel "1:19k" 1, artikel "1:19k" 2, artikel "1:19k" 5]
def Attestatieinstantie.juist (woonplaats : String) : Attestatieinstantie → Bool
  | .ambtenaar g => g == woonplaats
  | .consulair b => b

/-- Een verzoek om een attestatie de vita. -/
@[artikel "1:19k" 1, artikel "1:19k" 2]
structure Attestatieverzoek where
  /-- Heeft zijn gewone verblijfplaats in Nederland. -/
  verblijftInNederland : Bool
  woonplaats : String
  bij : Attestatieinstantie
  verschijntInPersoon : Bool
  /-- "Tenzij hij in de onmogelijkheid hiertoe verkeert". -/
  onmogelijk : Bool := false
  document : WetOpDeIdentificatieplicht.Document
  deriving DecidableEq, Repr

/-- Art. 1:19k lid 1 en 2: wordt de attestatie afgegeven? De vorm volgt uit bijlage 1 van de Overeenkomst van Parijs van 10 september 1998 (Trb. 2004, 283). -/
@[artikel "1:19k" 1, artikel "1:19k" 2]
def Attestatieverzoek.afgeven (v : Attestatieverzoek) : Bool :=
  v.verblijftInNederland && v.bij.juist v.woonplaats && (v.verschijntInPersoon || v.onmogelijk) && WetOpDeIdentificatieplicht.art1_identiteitsbewijs v.document

/-- **Voor een attestatie de vita ga je naar je eigen gemeente of een bevoegd consulaat, niet naar een andere gemeente.** Zonder identiteitsbewijs lukt het niet: anders dan bij een aangifte (art. 1:19e lid 8) noemt
art. 1:19k geen andere wijze. -/
theorem art1_19k_waar :
    let v : Attestatieverzoek := ⟨true, "Zwolle", .ambtenaar "Zwolle", true, false, .reisdocument .nationaalPaspoort true⟩
    v.afgeven = true ∧ { v with bij := .consulair true }.afgeven = true ∧ { v with bij := .ambtenaar "Assen" }.afgeven = false ∧ { v with verschijntInPersoon := false }.afgeven = false ∧
      { v with verschijntInPersoon := false, onmogelijk := true }.afgeven = true ∧ { v with document := .ander }.afgeven = false ∧ art1_19e_identiteit .ander true = true := by decide

/-- Art. 1:19k lid 3: de attestatie de vita is zes maanden geldig, "te rekenen vanaf de datum van afgifte". Gekozen lezing: de dag van afgifte telt mee, en op dezelfde datum zes maanden later is zij niet
meer geldig. -/
@[artikel "1:19k" 3]
def art1_19k_geldig (afgifte op : Dag) : Bool := decide (afgifte ≤ op) && decide (op < Kalender.maandenLater afgifte 6)

/-- **Een attestatie van 10 januari is op 9 juli nog geldig en op 10 juli niet meer.** Bestaat de dag zes maanden later niet, dan is de laatste dag van die maand de eerste ongeldige: afgegeven op 31 augustus 2023,
geldig tot en met 28 februari 2024. -/
theorem art1_19k_grens :
    let a := Datum.nr ⟨2024, 1, 10⟩
    let b := Datum.nr ⟨2023, 8, 31⟩
    art1_19k_geldig a a = true ∧ art1_19k_geldig a (Datum.nr ⟨2024, 7, 9⟩) = true ∧ art1_19k_geldig a (Datum.nr ⟨2024, 7, 10⟩) = false ∧
      art1_19k_geldig b (Datum.nr ⟨2024, 2, 28⟩) = true ∧ art1_19k_geldig b (Datum.nr ⟨2024, 2, 29⟩) = false := by decide +kernel

/-- Vereisten die iemand aan een buitenlands stuk kan stellen. -/
@[artikel "1:19k" 3]
inductive Formeelvereiste where
  | vertaling
  | legalisatie
  /-- "Enig soortgelijk formeel vereiste", zoals een apostille. -/
  | soortgelijk
  deriving DecidableEq, Repr

/-- Art. 1:19k lid 3, tweede zin: is zij te gebruiken als er vereisten ontbreken? Van al die vereisten is zij "vrijgesteld", dus wat ontbreekt doet er niet toe; alleen de zes maanden tellen. -/
@[artikel "1:19k" 3]
def art1_19k_bruikbaar (afgifte op : Dag) (_ontbreekt : List Formeelvereiste) : Bool := art1_19k_geldig afgifte op

/-- **Een attestatie de vita mag niet worden geweigerd omdat zij niet is vertaald of gelegaliseerd**, wel omdat zij te oud is. -/
theorem art1_19k_lid3_vrijgesteld (a : Dag) (o : List Formeelvereiste) (h : a < Kalender.maandenLater a 6) :
    art1_19k_bruikbaar a a o = true ∧ art1_19k_bruikbaar a (Kalender.maandenLater a 6) o = false := by
  simp [art1_19k_bruikbaar, art1_19k_geldig, h]

/-- Lid 4: wat op verzoek met de attestatie wordt meegegeven, en in welke taal. -/
@[artikel "1:19k" 4]
inductive Attestatiebijlage where
  /-- Onder a: de lijst van coderingen en de vertaling ervan. -/
  | coderingen (taal : String)
  /-- Onder b: de vertaling, met de termen uit de bijlage bij de Overeenkomst. -/
  | vertaling (taal : String)
  deriving DecidableEq, Repr

/-- Lid 4: de talen waarin de attestatie zelf wordt afgegeven. -/
@[artikel "1:19k" 4]
def art1_19k_lid4_talen : List String := ["Nederlands", "Frans"]

/-- Lid 4: kan de verzoeker deze bijlage krijgen? Onder a in een officiële taal van het land waar hij de attestatie overlegt (`landtalen`), onder b in een officiële taal van een land dat partij is bij de Overeenkomst
(`verdragstalen`). -/
@[artikel "1:19k" 4]
def Attestatiebijlage.mogelijk (landtalen verdragstalen : List String) : Attestatiebijlage → Bool
  | .coderingen t => landtalen.contains t
  | .vertaling t => verdragstalen.contains t

/-- **De codelijst is er in elke officiële taal van het land van bestemming, de vertaling alleen in een taal die in een verdragsland officieel is**, waar de attestatie ook heen gaat. Elke attestatie is er
in het Nederlands en het Frans. -/
theorem art1_19k_lid4_taal (land verdrag : List String) (t : String) (h : t ∈ land) :
    (Attestatiebijlage.coderingen t).mogelijk land verdrag = true ∧ ((Attestatiebijlage.vertaling t).mogelijk land verdrag = true ↔ t ∈ verdrag) ∧
      art1_19k_lid4_talen = ["Nederlands", "Frans"] := by
  simp [Attestatiebijlage.mogelijk, h, art1_19k_lid4_talen]

/-- Art. 1:19k lid 5: iedere belanghebbende kan een attestatie "die is afgegeven in een ander land dat partij is bij" de Overeenkomst in het Nederlands laten vertalen, of alleen de coderingen ervan, bij de ambtenaar
van zijn woonplaats of de bevoegde diplomatieke of consulaire autoriteit. -/
@[artikel "1:19k" 5]
def art1_19k_lid5_vertalen (belanghebbende uitAnderVerdragsland : Bool) (woonplaats : String) (bij : Attestatieinstantie) : Bool :=
  belanghebbende && uitAnderVerdragsland && bij.juist woonplaats

/-- **Wie belang heeft bij een Franse attestatie, vraagt in zijn eigen gemeente om een Nederlandse vertaling**; de verklaring van een ander land dan een verdragsland vertaalt de gemeente niet op grond van dit lid. -/
theorem art1_19k_lid5_wie (w : String) :
    art1_19k_lid5_vertalen true true w (.ambtenaar w) = true ∧ art1_19k_lid5_vertalen true true w (.consulair true) = true ∧ art1_19k_lid5_vertalen false true w (.ambtenaar w) = false ∧
      art1_19k_lid5_vertalen true false w (.ambtenaar w) = false ∧ art1_19k_lid5_vertalen true true w (.consulair false) = false := by
  simp [art1_19k_lid5_vertalen, Attestatieinstantie.juist]

end Wetgeving.BurgerlijkWetboek
