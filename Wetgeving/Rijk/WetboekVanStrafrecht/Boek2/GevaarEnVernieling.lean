import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.Overtredingen

/-!
# Wetboek van Strafrecht, Boek 2: gemeengevaarlijke misdrijven en vernieling

Bron: BWBR0001854, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0001854/2026-12-17>
Art. 157, 158, 161, 161bis, 161ter,
161sexies, 161septies, 162 en 163 (Titel VII) en art. 350, 350c, 351, 351bis en 352 (Titel XXVII).

APV 2:11 lid 3, 2:23 lid 2, 2:73a lid 5, 2:73b lid 3, 5:24 lid 4 en 5:28 lid 2 wijken voor "situaties
waarin wordt voorzien door het Wetboek van Strafrecht". `Situatie.voorziening` berekent uit de feiten
welke van deze strafbepalingen vervuld zijn. Alleen het voltooide feit telt; poging en deelneming niet.
De strafmaten en de andere artikelen van titel VII staan in `Gemeengevaar`, die van titel XXVII in
`Vernieling`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- De schuldvorm. -/
inductive Schuld where
  | opzet
  /-- "Hij aan wiens schuld te wijten is dat …". -/
  | schuld
  | geen
  deriving DecidableEq, Repr

/-- Gevaren en gevolgen die de artikelen van Titel VII noemen. -/
structure Gevaar where
  gemeenGevaarGoederen : Bool := false
  /-- Gemeen gevaar voor de verlening van diensten (art. 161sexies en 161septies). -/
  gemeenGevaarDiensten : Bool := false
  levensgevaar : Bool := false
  zwaarLetselGevaar : Bool := false
  /-- Gevaar voor de veiligheid van het verkeer (art. 162), of onveilig verkeer (art. 163). -/
  verkeer : Bool := false
  /-- Gevaar voor de openbare gezondheid (art. 161quater, 161quinquies, 173–173b). -/
  openbareGezondheid : Bool := false
  /-- Verhindering of bemoeilijking van de openbare drinkwatervoorziening (art. 172 en 173 lid 2). -/
  drinkwatervoorziening : Bool := false
  deriving DecidableEq, Repr

/-- Eén gedraging met haar gevolgen. -/
structure Gevolgen where
  /-- Gevaar dat te duchten was (de opzettelijke misdrijven). -/
  teDuchten : Gevaar := {}
  /-- Gevaar dat werkelijk ontstond (de schuldmisdrijven). -/
  ontstaan : Gevaar := {}
  /-- Stroomlevering ten algemenen nutte is verhinderd of bemoeilijkt. -/
  stroomleveringVerhinderd : Bool := false
  /-- Gegevensverwerking ten algemenen nutte bemoeilijkt, of een openbaar telecommunicatienetwerk
  of openbare telecommunicatiedienst gestoord. -/
  telecommunicatieGestoord : Bool := false
  dood : Bool := false
  /-- Een vaartuig of luchtvaartuig is gezonken, gestrand of verongelukt (art. 166 en 167). -/
  schipbreuk : Bool := false
  /-- Opslag, verwerking of overdracht van gegevens is verhinderd of bemoeilijkt, ook zonder algemeen nut (art. 350c). -/
  gegevensverwerkingGehinderd : Bool := false
  deriving DecidableEq, Repr

/-! ## Art. 157 en 158: brand, ontploffing, overstroming -/

/-- Art. 157 en 158: feiten. -/
@[artikel "157"]
structure Art157_Feiten where
  /-- Brand, een ontploffing of een overstroming is veroorzaakt. -/
  brandOntploffingOfOverstroming : Bool
  schuld : Schuld
  gevolgen : Gevolgen := {}
  deriving DecidableEq, Repr

/-- Art. 157: opzettelijk, met te duchten gemeen gevaar voor goederen, levensgevaar of gevaar voor
zwaar lichamelijk letsel. -/
@[artikel "157"]
def art157_vervuld (f : Art157_Feiten) : Bool :=
  f.brandOntploffingOfOverstroming && f.schuld == .opzet &&
    (f.gevolgen.teDuchten.gemeenGevaarGoederen || f.gevolgen.teDuchten.levensgevaar ||
      f.gevolgen.teDuchten.zwaarLetselGevaar)

/-- Art. 158: door schuld, met werkelijk ontstaan gevaar of de dood als gevolg. -/
@[artikel "158"]
def art158_vervuld (f : Art157_Feiten) : Bool :=
  f.brandOntploffingOfOverstroming && f.schuld == .schuld &&
    (f.gevolgen.ontstaan.gemeenGevaarGoederen || f.gevolgen.ontstaan.levensgevaar ||
      f.gevolgen.ontstaan.zwaarLetselGevaar || f.gevolgen.dood)

/-! ## Aantasting van werken en goederen -/

/-- Wat iemand met een werk of goed doet. -/
inductive Aantasting where
  | vernielen
  | beschadigen
  | onbruikbaarMaken
  | onklaarMaken
  | wegmaken
  /-- Stoornis in de gang of werking veroorzaken. -/
  | stoornis
  /-- Een genomen veiligheidsmaatregel verijdelen. -/
  | veiligheidsmaatregelVerijdelen
  /-- Een openbare land- of waterweg versperren. -/
  | versperren
  deriving DecidableEq, Repr

/-- Eigenschappen van het werk of goed. Een object kan er meer hebben: een sluis dient het
openbaar verkeer én de waterkering. -/
structure Object where
  /-- Elektriciteitswerk (art. 161bis, 161ter, 351). -/
  elektriciteitswerk : Bool := false
  /-- Geautomatiseerd werk of werk voor telecommunicatie (art. 161sexies, 161septies, 351). -/
  geautomatiseerdOfTelecom : Bool := false
  /-- Werk dienende voor het openbaar verkeer of het luchtverkeer (art. 162, 163). -/
  werkOpenbaarVerkeer : Bool := false
  /-- Openbare land- of waterweg (art. 162, 163). -/
  openbareLandOfWaterweg : Bool := false
  spoorwegwerk : Bool := false
  /-- Werk dienend tot waterkering, waterlozing, gas- of waterleiding of riolering (art. 351). -/
  waterkeringLozingLeidingOfRiolering : Bool := false
  /-- Ten algemenen nutte gebezigd (art. 351). -/
  algemeenNut : Bool := false
  /-- Goed of werk ten behoeve van de landsverdediging (art. 351). -/
  landsverdediging : Bool := false
  /-- Gebouw, vaartuig of zijn lading, installatie ter zee of luchtvaartuig (art. 352). -/
  gebouwOfVaartuig : Bool := false
  /-- Een dier (art. 350 lid 2). -/
  dier : Bool := false
  /-- Behoort geheel of ten dele aan een ander toe (art. 350, 352). -/
  vanEenAnder : Bool := false
  deriving DecidableEq, Repr

/-- Feiten bij de aantasting van een werk of goed. -/
structure Aantastingsfeiten where
  aantasting : Aantasting
  object : Object
  schuld : Schuld
  wederrechtelijk : Bool
  gevolgen : Gevolgen := {}
  deriving DecidableEq, Repr

/-- De gedragingen van art. 161bis, 161ter, 161sexies en 161septies. -/
def Aantasting.storendeAantasting : Aantasting → Bool
  | .vernielen | .beschadigen | .onbruikbaarMaken | .stoornis | .veiligheidsmaatregelVerijdelen => true
  | _ => false

/-- Art. 161: opzettelijke aantasting van een werk voor waterkering, waterlozing, gas, water of riolering, met te duchten
gevaar voor een overstroming, voor goederen of voor levens. -/
@[artikel "161"]
def art161_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.waterkeringLozingLeidingOfRiolering && f.schuld == .opzet &&
    [.vernielen, .beschadigen, .onbruikbaarMaken].contains f.aantasting &&
    (f.gevolgen.teDuchten.gemeenGevaarGoederen || f.gevolgen.teDuchten.levensgevaar)

/-- Art. 161bis: opzettelijke aantasting van een elektriciteitswerk. -/
@[artikel "161bis"]
def art161bis_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.elektriciteitswerk && f.aantasting.storendeAantasting && f.schuld == .opzet &&
    (f.gevolgen.stroomleveringVerhinderd || f.gevolgen.teDuchten.gemeenGevaarGoederen ||
      f.gevolgen.teDuchten.levensgevaar)

/-- Art. 161ter: aantasting van een elektriciteitswerk door schuld. -/
@[artikel "161ter"]
def art161ter_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.elektriciteitswerk && f.aantasting.storendeAantasting && f.schuld == .schuld &&
    (f.gevolgen.stroomleveringVerhinderd || f.gevolgen.ontstaan.gemeenGevaarGoederen ||
      f.gevolgen.ontstaan.levensgevaar || f.gevolgen.dood)

/-- Art. 161sexies: opzettelijke aantasting van een geautomatiseerd werk of werk voor
telecommunicatie. -/
@[artikel "161sexies"]
def art161sexies_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.geautomatiseerdOfTelecom && f.aantasting.storendeAantasting && f.schuld == .opzet &&
    (f.gevolgen.teDuchten.gemeenGevaarGoederen || f.gevolgen.teDuchten.gemeenGevaarDiensten ||
      f.gevolgen.teDuchten.levensgevaar)

/-- Art. 161septies: dezelfde aantasting door schuld. -/
@[artikel "161septies"]
def art161septies_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.geautomatiseerdOfTelecom && f.aantasting.storendeAantasting && f.schuld == .schuld &&
    (f.gevolgen.telecommunicatieGestoord || f.gevolgen.ontstaan.gemeenGevaarGoederen ||
      f.gevolgen.ontstaan.gemeenGevaarDiensten || f.gevolgen.ontstaan.levensgevaar || f.gevolgen.dood)

/-- De gedragingen van art. 162 en 163: een verkeerswerk aantasten, een openbare weg versperren of
een veiligheidsmaatregel voor een van beide verijdelen. -/
@[artikel "162", artikel "163"]
def art162_163_gedraging (f : Aantastingsfeiten) : Bool :=
  match f.aantasting with
  | .vernielen | .beschadigen | .onbruikbaarMaken => f.object.werkOpenbaarVerkeer
  | .versperren => f.object.openbareLandOfWaterweg
  | .veiligheidsmaatregelVerijdelen => f.object.werkOpenbaarVerkeer || f.object.openbareLandOfWaterweg
  | _ => false

/-- Art. 162: opzettelijk, met te duchten gevaar voor de veiligheid van het verkeer. -/
@[artikel "162"]
def art162_vervuld (f : Aantastingsfeiten) : Bool :=
  art162_163_gedraging f && f.schuld == .opzet && f.gevolgen.teDuchten.verkeer

/-- Art. 163: door schuld, waardoor het verkeer onveilig wordt of iemand overlijdt. -/
@[artikel "163"]
def art163_vervuld (f : Aantastingsfeiten) : Bool :=
  art162_163_gedraging f && f.schuld == .schuld && (f.gevolgen.ontstaan.verkeer || f.gevolgen.dood)

/-- Art. 350: opzettelijk en wederrechtelijk vernielen, beschadigen, onbruikbaar maken of wegmaken
van een goed (lid 1) of dier (lid 2) van een ander. Het doden van een dier (lid 2) is `vernielen`. -/
@[artikel "350"]
def art350_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.vanEenAnder && f.schuld == .opzet && f.wederrechtelijk &&
    match f.aantasting with
    | .vernielen | .beschadigen | .onbruikbaarMaken | .wegmaken => true
    | _ => false

/-- De objecten van art. 351 en 351bis. "Voor zover ten algemenen nutte gebezigd" geldt niet voor
goederen of werken van de landsverdediging. -/
@[artikel "351"]
def Object.art351_werk (o : Object) : Bool :=
  (o.algemeenNut && (o.spoorwegwerk || o.elektriciteitswerk || o.geautomatiseerdOfTelecom ||
    o.waterkeringLozingLeidingOfRiolering)) || o.landsverdediging

/-- De gedragingen van art. 351 en 351bis. -/
@[artikel "351"]
def Aantasting.art351 : Aantasting → Bool
  | .vernielen | .beschadigen | .onbruikbaarMaken | .onklaarMaken | .wegmaken => true
  | _ => false

/-- Art. 351: opzettelijke en wederrechtelijke aantasting van een werk van algemeen nut. -/
@[artikel "351"]
def art351_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.art351_werk && f.aantasting.art351 && f.schuld == .opzet && f.wederrechtelijk

/-- Art. 351bis: dezelfde aantasting door schuld. -/
@[artikel "351bis"]
def art351bis_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.art351_werk && f.aantasting.art351 && f.schuld == .schuld

/-- Art. 352: opzettelijke en wederrechtelijke aantasting van een gebouw of vaartuig van een ander. -/
@[artikel "352"]
def art352_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.gebouwOfVaartuig && f.object.vanEenAnder && f.schuld == .opzet && f.wederrechtelijk &&
    match f.aantasting with
    | .vernielen | .beschadigen | .onbruikbaarMaken | .onklaarMaken => true
    | _ => false

/-- Art. 350c: opzettelijke aantasting van een geautomatiseerd werk of werk voor telecommunicatie, waardoor wederrechtelijk de
gegevensverwerking wordt gehinderd of een telecommunicatienetwerk of -dienst wordt gestoord. Van wie het werk is, doet niet
ter zake. -/
@[artikel "350c" 1]
def art350c_vervuld (f : Aantastingsfeiten) : Bool :=
  f.object.geautomatiseerdOfTelecom && f.aantasting.storendeAantasting && f.schuld == .opzet && f.wederrechtelijk &&
    (f.gevolgen.gegevensverwerkingGehinderd || f.gevolgen.telecommunicatieGestoord)

/-- De bepalingen die een aantasting vervult. -/
def Aantastingsfeiten.vervuld (f : Aantastingsfeiten) : List Bepaling :=
  [(art161_vervuld f, "161"), (art161bis_vervuld f, "161bis"), (art161ter_vervuld f, "161ter"),
   (art161sexies_vervuld f, "161sexies"), (art161septies_vervuld f, "161septies"),
   (art162_vervuld f, "162"), (art163_vervuld f, "163"), (art350_vervuld f, "350"),
   (art350c_vervuld f, "350c"),
   (art351_vervuld f, "351"), (art351bis_vervuld f, "351bis"), (art352_vervuld f, "352")].filterMap
    fun (b, a) => if b then some (.boek2 a) else none

/-! ## De voorziening door het hele wetboek -/

/-- De feiten waarmee een APV-artikel vraagt of het Wetboek van Strafrecht in de situatie voorziet.
Wat niet speelt, blijft `none`. -/
structure Situatie where
  brandOfOntploffing : Option Art157_Feiten := none
  aantasting : Option Aantastingsfeiten := none
  /-- Art. 427 onder 1° tot en met 6°. -/
  kelderopening : Option Art427_Onder1 := none
  voorwerpOfOpgraving : Option Art427_Onder2 := none
  verrichtingAanWeg : Option Art427_Onder3 := none
  uitGebouw : Option Art427_Onder4 := none
  dierOpWeg : Option Art427_Onder5 := none
  versperring : Option Art427_Onder6 := none
  /-- Art. 429 onder 1°, 3° en de overige onderdelen. -/
  vuur : Option Art429_Onder1 := none
  natuurbrand : Option Art429_Onder3 := none
  overig429 : Option Art429_Overig := none
  /-- Art. 424, 426bis en 431: baldadigheid, opdringen en burengerucht. -/
  straatschenderij : Option Art424_Feiten := none
  belemmeren : Option Art426bis_Feiten := none
  burengerucht : Option Art431_Feiten := none
  deriving DecidableEq, Repr

/-- De bepaling als haar delictsomschrijving vervuld is. -/
def bijVervulling {α : Type} (feiten : Option α) (vervuld : α → Bool) (b : Bepaling) : List Bepaling :=
  if feiten.any vervuld then [b] else []

/-- Alle vervulde bepalingen, als `Voorziening`. -/
def Situatie.voorziening (s : Situatie) : Voorziening where
  vervuld :=
    bijVervulling s.brandOfOntploffing art157_vervuld (.boek2 "157") ++
    bijVervulling s.brandOfOntploffing art158_vervuld (.boek2 "158") ++
    (s.aantasting.map Aantastingsfeiten.vervuld).getD [] ++
    bijVervulling s.kelderopening art427_onder1_vervuld (.art427 1) ++
    bijVervulling s.voorwerpOfOpgraving art427_onder2_vervuld (.art427 2) ++
    bijVervulling s.verrichtingAanWeg art427_onder3_vervuld (.art427 3) ++
    bijVervulling s.uitGebouw art427_onder4_vervuld (.art427 4) ++
    bijVervulling s.dierOpWeg art427_onder5_vervuld (.art427 5) ++
    bijVervulling s.versperring art427_onder6_vervuld (.art427 6) ++
    bijVervulling s.vuur art429_onder1_vervuld (.art429 1) ++
    bijVervulling s.natuurbrand art429_onder3_vervuld (.art429 3) ++
    bijVervulling s.overig429 art429_overig_vervuld (.art429 ((s.overig429.map (·.onder)).getD 0)) ++
    bijVervulling s.straatschenderij art424_lid1_vervuld .art424 ++
    bijVervulling s.belemmeren art426bis_vervuld .art426bis ++
    bijVervulling s.burengerucht art431_vervuld .art431

/-- Koppelpunt: voorziet het Wetboek van Strafrecht in de situatie? -/
def Situatie.voorziet (s : Situatie) : Bool := s.voorziening.voorziet

/-- Zonder strafrechtelijk relevante feiten voorziet het wetboek nergens in. -/
theorem situatie_leeg : Situatie.voorziet {} = false := by decide

/-- APV 5:24: een voorwerp dat zonder verlof een openbare waterweg verspert valt onder art. 427
onder 6°, ook zonder verkeersgevaar. -/
example : (Situatie.voorziening
    { versperring := some ⟨true, true, false⟩ }).vervuld = [.art427 6] := by decide

/-- APV 5:28: wie opzettelijk en wederrechtelijk een gemeentelijke sluis beschadigt die tot waterkering
dient, vervult art. 350 en 351. Het APV-verbod wijkt dan. -/
example : (Situatie.voorziening { aantasting := some {
      aantasting := .beschadigen, schuld := .opzet, wederrechtelijk := true
      object := { werkOpenbaarVerkeer := true, waterkeringLozingLeidingOfRiolering := true
                  algemeenNut := true, vanEenAnder := true } } }).vervuld =
    [.boek2 "350", .boek2 "351"] := by decide

/-- APV 5:28: dezelfde schade door onachtzaamheid aan een aanlegpaal zonder verkeersgevaar is niet
strafbaar in deze artikelen. Het APV-verbod houdt daar eigen betekenis. -/
example : Situatie.voorziet { aantasting := some {
      aantasting := .beschadigen, schuld := .schuld, wederrechtelijk := true
      object := { werkOpenbaarVerkeer := true, vanEenAnder := true } } } = false := by decide

/-- APV 2:73a: carbidschieten waardoor de nachtrust kan worden verstoord, valt onder art. 431, ook
zonder gevaar. -/
example : (Situatie.voorziening { burengerucht := some ⟨true, true⟩ }).vervuld = [.art431] := by decide

/-- APV 2:73a: carbidschieten zonder gevaar vervult art. 157 niet; met te duchten gemeen gevaar voor
goederen wel. -/
example : Situatie.voorziet { brandOfOntploffing := some ⟨true, .opzet, {}⟩ } = false ∧
    Situatie.voorziet {
      brandOfOntploffing := some ⟨true, .opzet, { teDuchten := { gemeenGevaarGoederen := true } }⟩ } = true := by decide

end Wetgeving.WetboekVanStrafrecht
