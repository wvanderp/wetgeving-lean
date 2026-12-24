import Wetgeving.Rijk.Grondwet.H01.Proces
import Wetgeving.Rijk.Grondwet.H05.Wetgeving
import Wetgeving.Rijk.Grondwet.H08.Herziening

/-!
# Grondwet, additionele artikelen V, IX en XIX

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

De overige additionele artikelen zijn vervallen. Art. IV wijzigt het Statuut en bevat voor de Grondwet geen regel. Het formulier van
kennisgeving uit art. XIX staat bij art. 87 (`art87_lid2_formulier`).
-/

namespace Wetgeving.Grondwet

/-! ## Art. V: overgang naar het nieuwe art. 137 -/

/-- Welke tekst van art. 137 geldt voor een voorstel. -/
@[artikel "V" 1]
inductive Tekst137 where
  /-- De tekst van vóór 30 augustus 2022. -/
  | oud
  /-- De huidige tekst. -/
  | huidig
  deriving DecidableEq, Repr

/-- Add. art. V lid 1: het oude art. 137 "blijft van kracht" voor een voorstel waarvan de verklaringswet "is bekendgemaakt vóór de datum
waarop de Tweede Kamer is gekozen die zitting heeft op de datum van inwerkingtreding van dit artikel". -/
@[artikel "V" 1]
def artV_lid1_tekst (bekendmakingWet verkiezingZittendeKamer : Dag) : Tekst137 :=
  if bekendmakingWet < verkiezingZittendeKamer then .oud else .huidig

/-- Het artikel trad op 30 augustus 2022 in werking; de toen zittende Tweede Kamer was op 17 maart 2021 gekozen. Een verklaringswet van
16 maart 2021 valt dus onder de oude tekst, een van 17 maart 2021 onder de nieuwe. -/
theorem artV_lid1_grens :
    artV_lid1_tekst (Datum.nr ⟨2021, 3, 16⟩) (Datum.nr ⟨2021, 3, 17⟩) = .oud ∧
      artV_lid1_tekst (Datum.nr ⟨2021, 3, 17⟩) (Datum.nr ⟨2021, 3, 17⟩) = .huidig := by decide

/-- Voor een voorstel onder de huidige tekst had de toen zittende kamer geen tweede lezing kunnen houden: zij was niet gekozen na de
bekendmaking. Het overgangsrecht laat dus geen voorstel tussen wal en schip vallen. -/
theorem artV_lid1_sluitAan (b v : Dag) (rest : List Dag) (h : artV_lid1_tekst b v = .huidig) :
    art137_lid3_kamer b (v :: rest) = art137_lid3_kamer b rest := by
  have : ¬ b < v := by
    intro hb; simp [artV_lid1_tekst, hb] at h
  simp [art137_lid3_kamer, this]

/-- Add. art. V lid 2: de tekst die art. 137 lid 3 krijgt als een wijziging in werking treedt waardoor de tweede lezing in de verenigde
vergadering plaatsvindt. Dan volstaan twee derden van de kamers samen. Op de peildatum was dat niet gebeurd. -/
@[artikel "V" 2]
def artV_lid2_tweedeLezing (tweedeKamer eersteKamer : Stemming) : Bool := tweederde (verenigd tweedeKamer eersteKamer)

/-- De tweede lezing volgens de geldende tekst van art. 137 lid 3, zonder de termijnen. -/
def tweedeLezingApart (tweedeKamer eersteKamer : Stemming) : Bool := tweederde tweedeKamer && tweederde eersteKamer

/-- De verenigde vergadering is nooit strenger dan de geldende regeling: wat nu slaagt, slaagt ook daar. -/
theorem artV_lid2_nooitStrenger (t e : Stemming) (h : tweedeLezingApart t e = true) : artV_lid2_tweedeLezing t e = true := by
  simp only [tweedeLezingApart, Bool.and_eq_true] at h
  exact tweederde_verenigd t e h.1 h.2

/-- Zij is soms soepeler: een derde plus een van de Eerste Kamer kan een voorstel dan niet meer tegenhouden. Met 101 van 150 en 49 van
75 stemmen haalt het de tweede lezing alleen in de verenigde vergadering. -/
theorem artV_lid2_soepeler :
    artV_lid2_tweedeLezing ⟨150, 150, 101, 49⟩ ⟨75, 75, 49, 26⟩ = true ∧
      tweedeLezingApart ⟨150, 150, 101, 49⟩ ⟨75, 75, 49, 26⟩ = false := by decide

/-- Add. art. V lid 3: het artikel vervalt "op een bij wet te bepalen tijdstip", nadat de voorstellen van lid 1 en 2 zijn afgehandeld. -/
@[artikel "V" 3]
def artV_lid3_kanVervallen (voorstellenAfgerond : Bool) (tijdstipBepaaldBij : Grondslag) : Bool :=
  voorstellenAfgerond && bijDeWet tijdstipBepaaldBij

/-! ## Art. IX: Besluit Buitengewoon Strafrecht -/

/-- Add. art. IX: "Artikel 16 is niet van toepassing ten aanzien van feiten, strafbaar gesteld krachtens het Besluit Buitengewoon
Strafrecht." Dat besluit uit 1943 stelde ook feiten strafbaar van vóór zijn totstandkoming. -/
@[artikel "IX", artikel "16"]
def artIX_strafbaar (feit : Datum) (bepalingen : List Strafbepaling) (volgensBesluitBuitengewoonStrafrecht : Bool) : Bool :=
  volgensBesluitBuitengewoonStrafrecht || art16_strafbaar feit bepalingen

/-- De uitzondering is de enige: buiten dat besluit geldt art. 16 onverkort. -/
theorem artIX_verderArt16 (feit : Datum) (bs : List Strafbepaling) :
    artIX_strafbaar feit bs false = art16_strafbaar feit bs := by simp [artIX_strafbaar]

/-! ## Art. XIX: formulieren uit de Grondwet van 1972 -/

/-- Add. art. XIX noemt deze artikelen van de tekst van 1972. -/
@[artikel "XIX"]
def artXIX_genoemd : List Nat := [81, 123, 124, 127, 128, 130]

/-- De tekst in het Basiswettenbestand drukt alleen de formulieren van deze artikelen af. -/
@[artikel "XIX"]
def artXIX_afgedrukt : List Nat := [81, 130]

/-- Van vier van de zes artikelen die van kracht blijven, ontbreekt de tekst (zie `BEVINDINGEN.md`). -/
theorem artXIX_ontbreekt : artXIX_genoemd.filter (fun a => !artXIX_afgedrukt.contains a) = [123, 124, 127, 128] := by decide

/-- Add. art. XIX: de formulieren blijven van kracht "totdat daarvoor een regeling is getroffen". -/
@[artikel "XIX"]
def artXIX_vanKracht (regelingGetroffen : Bool) : Bool := !regelingGetroffen

end Wetgeving.Grondwet
