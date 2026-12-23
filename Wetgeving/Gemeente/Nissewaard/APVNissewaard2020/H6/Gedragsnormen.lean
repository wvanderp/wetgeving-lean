import Lean
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Burgemeester
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Dieren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Nachtverblijf
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Sluitingsbevelen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Intrekking
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H4.Festiviteiten
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Collecteren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Crossterreinen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Parkeren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Snuffelmarkten
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Standplaatsen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Venten
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.VuurEnAs
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Water

/-!
# Hoofdstuk 6 — de gedragsnormen van de APV

6:1 stelt straf op "overtreding van het bij of krachtens de volgende artikelen bepaalde". Of een artikel is
overtreden, zegt het artikel zelf. `Gedragsnorm v P` betekent: `P` is de overtreding van het voorschrift
`v`, uitgerekend door dat artikel. De lijst bevat elk verbod en elke plicht voor burgers en bedrijven uit de
hoofdstukken 2 tot en met 5, ook de normen die 6:1 niet noemt. Plichten van het college, de burgemeester
of de raad staan er niet in, en ook geen vereisten voor een aanvraag.
-/

namespace Wetgeving.APVNissewaard2020.H6

open Wetgeving.APVNissewaard2020

/-- Een verwijzing naar (een deel van) een artikel: artikel, eventueel lid, eventueel
onderdeel (letter). `none` = het hele artikel resp. het hele lid. -/
structure Verwijzing where
  art : ArtId
  lid : Option Nat := none
  sub : Option Suffix := none
  deriving DecidableEq, Repr

/-- De gemeten geluidsnorm in een situatie die 4:2, 4:3 en 4:5 zelf bepalen. -/
def geluidsnormOverschreden (s : H4.Geluidsituatie) (g : H4.Grootheid) (punt : H4.Meetlocatie)
    (hoogte : Bool) (meting : H4.Geluidsmeting) (regime : H4.Regime → Bool) : Bool :=
  regime (H4.art4_geldendRegime s) &&
    (H4.art4_geluidsnormOverschreden s g punt hoogte meting == some true)

/-- De tabel van 4:2 lid 6 geldt. -/
def isFestiviteitstabel : H4.Regime → Bool
  | .festiviteitstabel _ => true
  | _ => false

/-- De tabel van 4:5 lid 2 geldt. -/
def isOnversterkteMuziek : H4.Regime → Bool
  | .onversterkteMuziek _ => true
  | _ => false

section
variable (i : Wetgeving.ActiviteitenbesluitMilieubeheer.Inrichtingfeiten)
  (l : Wetgeving.CollectieveFestiviteitenNissewaard.Plaats) (t : Moment)
  (aanwijzingen : List H4.Art4_2_Aanwijzing) (meldingen : List H4.Art4_3_Melding) (bebouwd : Bool)
  (muziek : Option H4.Muziek) (g : H4.Grootheid) (punt : H4.Meetlocatie) (hoogte : Bool)
  (meting : H4.Geluidsmeting)

/-- 4:2 lid 6: te veel geluid tijdens een collectieve festiviteit. -/
def collectieveNormOverschreden : Bool :=
  let s := H4.art4_geluidsituatie i l t aanwijzingen meldingen bebouwd muziek
  (s.koningsdag || s.collectief) && geluidsnormOverschreden s g punt hoogte meting isFestiviteitstabel

/-- 4:3 lid 7: te veel geluid tijdens een incidentele festiviteit. -/
def incidenteleNormOverschreden : Bool :=
  let s := H4.art4_geluidsituatie i l t aanwijzingen meldingen bebouwd muziek
  s.incidenteel && geluidsnormOverschreden s g punt hoogte meting isFestiviteitstabel

/-- 4:5 leden 1 en 2: te veel geluid van onversterkte muziek. -/
def onversterkteNormOverschreden : Bool :=
  geluidsnormOverschreden (H4.art4_geluidsituatie i l t aanwijzingen meldingen bebouwd muziek) g punt
    hoogte meting isOnversterkteMuziek
end

/-- De overtreding van een voorschrift is precies de uitkomst van het artikel zelf. -/
inductive Gedragsnorm : Verwijzing → Prop → Prop where
  | art2_1_lid1 (s) :
      Gedragsnorm ⟨⟨2, 1, .geen⟩, some 1, none⟩ (H2.art2_1_lid1_verboden s)
  | art2_1_lid2 (p a van m opgevolgd) :
      Gedragsnorm ⟨⟨2, 1, .geen⟩, some 2, none⟩
        (H2.art2_1_lid2_bevelPlicht p a van m ∧ opgevolgd = false)
  | art2_1_lid3 (s) :
      Gedragsnorm ⟨⟨2, 1, .geen⟩, some 3, none⟩ (H2.art2_1_lid3_verboden s)
  | art2_3_lid1 (s) :
      Gedragsnorm ⟨⟨2, 3, .geen⟩, some 1, none⟩ (¬ H2.art2_3_lid1_nageleefd s)
  | art2_6_lid1 (besluiten p l d verspreiden huisAanHuis ontheffing) :
      Gedragsnorm ⟨⟨2, 6, .geen⟩, some 1, none⟩
        (H2.art2_6_verboden besluiten p l d verspreiden huisAanHuis ontheffing)
  | art2_9_lid1 (lezing besluiten p l d o ontheffing) :
      Gedragsnorm ⟨⟨2, 9, .geen⟩, some 1, none⟩ (H2.art2_9_verboden lezing besluiten p l d o ontheffing)
  | art2_10_lid1 (s) :
      Gedragsnorm ⟨⟨2, 10, .geen⟩, some 1, none⟩ (H2.art2_10_verboden s)
  | art2_11_lid1 (s) :
      Gedragsnorm ⟨⟨2, 11, .geen⟩, some 1, none⟩ (H2.art2_11_verboden s)
  | art2_12_lid1 (maakt naar vergunningGevolgd b) :
      Gedragsnorm ⟨⟨2, 12, .geen⟩, some 1, none⟩ (H2.art2_12_verboden maakt naar vergunningGevolgd b)
  | art2_14_lid1 (teken verwijderd winkel afstandM) :
      Gedragsnorm ⟨⟨2, 14, .geen⟩, some 1, none⟩
        (¬ H2.art2_14_lid1_nageleefd teken verwijderd winkel afstandM)
  | art2_14_lid2 (p achtergelaten) :
      Gedragsnorm ⟨⟨2, 14, .geen⟩, some 2, none⟩ (H2.art2_14_lid2_verboden p achtergelaten)
  | art2_15 (belemmerd hinder) :
      Gedragsnorm ⟨⟨2, 15, .geen⟩, none, none⟩ (H2.art2_15_verboden belemmerd hinder)
  | art2_16 (a h bevoegd) :
      Gedragsnorm ⟨⟨2, 16, .geen⟩, none, none⟩ (H2.art2_16_verboden a h bevoegd)
  | art2_17_lid1 (b naast lager gevaar o1 o3) :
      Gedragsnorm ⟨⟨2, 17, .geen⟩, some 1, none⟩ (H2.art2_17_overtreding b naast lager gevaar o1 o3)
  | art2_19_lid1 (s) :
      Gedragsnorm ⟨⟨2, 19, .geen⟩, some 1, none⟩ (H2.art2_19_verboden s)
  | art2_21_lid1 (b recht zaak voorziening ow beschikking gedoogt) :
      Gedragsnorm ⟨⟨2, 21, .geen⟩, some 1, none⟩
        (H2.art2_21_gedoogplicht b recht zaak voorziening ow beschikking ∧ gedoogt = false)
  | art2_23_lid1 (lezing s) :
      Gedragsnorm ⟨⟨2, 23, .geen⟩, some 1, none⟩ (H2.art2_23_verboden lezing s)
  | art2_25_lid1 (a c e organiseert vergunning verbod) :
      Gedragsnorm ⟨⟨2, 25, .geen⟩, some 1, none⟩
        (H2.art2_25_verboden a c e organiseert vergunning verbod)
  | art2_26 (op a verstoord) :
      Gedragsnorm ⟨⟨2, 26, .geen⟩, none, none⟩ (H2.art2_26_verboden op a verstoord)
  | art2_28_lid1 (r l lid3 vergunning) :
      Gedragsnorm ⟨⟨2, 28, .geen⟩, some 1, none⟩ (H2.art2_28_lid1_verboden r l lid3 vergunning)
  | art2_28c_lid3 (vergunning aanhangsel) :
      Gedragsnorm ⟨⟨2, 28, .c⟩, some 3, none⟩ (¬ H2.art2_28c_lid3_nageleefd vergunning aanhangsel)
  | art2_28e (r geopend vergunning aanwezigen verzoeken) :
      Gedragsnorm ⟨⟨2, 28, .e⟩, none, none⟩
        (H2.art2_28e_verboden r geopend vergunning aanwezigen verzoeken)
  | art2_28g_lid1 (vergund werkelijk wijziging melding) :
      Gedragsnorm ⟨⟨2, 28, .g⟩, some 1, none⟩
        (¬ H2.art2_28g_lid1_nageleefd vergund werkelijk wijziging melding)
  | art2_28i_lid1 (beeindiging melding) :
      Gedragsnorm ⟨⟨2, 28, .i⟩, some 1, none⟩
        (Option.any (H2.art2_28i_lid1_tijdig beeindiging) melding = false)
  | art2_29_lid1 (i t) :
      Gedragsnorm ⟨⟨2, 29, .geen⟩, some 1, none⟩ (H2.art2_29_overtredingInrichting i t)
  | art2_29_lid9 (wm i t geopend) :
      Gedragsnorm ⟨⟨2, 29, .geen⟩, some 9, none⟩ (H2.art2_29_lid9_overtredingTerras wm i t geopend)
  | art2_30_lid1 (i t) :
      Gedragsnorm ⟨⟨2, 30, .geen⟩, some 1, none⟩ (H2.art2_30_overtreding i t)
  | art2_31 (i g personeel t) :
      Gedragsnorm ⟨⟨2, 31, .geen⟩, none, none⟩ (H2.art2_31_verboden i g personeel t)
  | art2_32 (r h) :
      Gedragsnorm ⟨⟨2, 32, .geen⟩, none, none⟩ (H2.art2_32_overtreding r h)
  | art2_34b_lid1 (o doel drank activiteiten ontheffing t) :
      Gedragsnorm ⟨⟨2, 34, .b⟩, some 1, none⟩
        (H2.art2_34b_lid1_4_overtreding o doel drank activiteiten ontheffing t)
  | art2_34b_lid5 (alle b mededinging) :
      Gedragsnorm ⟨⟨2, 34, .b⟩, some 5, none⟩ (H2.art2_34b_lid5_6_verboden alle b mededinging)
  | art2_36 (r g dag kennisgeving) :
      Gedragsnorm ⟨⟨2, 36, .geen⟩, none, none⟩ (¬ H2.art2_36_nageleefd r g dag kennisgeving)
  | art2_36a (r naam woonplaats aankomst vertrek waar) :
      Gedragsnorm ⟨⟨2, 36, .a⟩, none, none⟩
        (¬ H2.art2_36a_nageleefd r naam woonplaats aankomst vertrek waar)
  | art2_37b_lid1 {Adres : Type} [DecidableEq Adres] (pand gebieden op vergunning woonvorm)
      (eigen : Option (H2.Art2_37b_EigenWoning Adres)) :
      Gedragsnorm ⟨⟨2, 37, .b⟩, some 1, none⟩
        (H2.art2_37b_verboden pand gebieden op vergunning woonvorm eigen)
  | art2_37d (pand bestaand aanvraag) :
      Gedragsnorm ⟨⟨2, 37, .d⟩, none, none⟩ (¬ H2.art2_37d_nageleefd pand bestaand aanvraag)
  | art2_38 (s g t) :
      Gedragsnorm ⟨⟨2, 38, .geen⟩, none, none⟩ (H2.art2_38_overtreding s g t)
  | art2_38a_lid3 (besluiten a vergunning d) :
      Gedragsnorm ⟨⟨2, 38, .a⟩, some 3, none⟩ (H2.art2_38a_lid3_verboden besluiten a vergunning d)
  | art2_38a_lid10 (besluiten sluiting d betreedt toestemming) :
      Gedragsnorm ⟨⟨2, 38, .a⟩, some 10, none⟩
        (H2.art2_38a_lid10_verboden besluiten sluiting d betreedt toestemming)
  | art2_38a_lid12 (v geopend aanwezigen) :
      Gedragsnorm ⟨⟨2, 38, .a⟩, some 12, none⟩ (H2.art2_38a_lid12_verboden v geopend aanwezigen)
  | art2_38a_lid13 (b toezicht) :
      Gedragsnorm ⟨⟨2, 38, .a⟩, some 13, none⟩ (¬ H2.art2_38a_lid13_nageleefd b toezicht)
  | art2_39 (g vergunning aanbod hal) :
      Gedragsnorm ⟨⟨2, 39, .geen⟩, none, none⟩ (H2.art2_39_verboden g vergunning aanbod hal)
  | art2_40 (h toestellen) :
      Gedragsnorm ⟨⟨2, 40, .geen⟩, none, none⟩ (¬ H2.art2_40_toegestaan h toestellen)
  | art2_41 (s) :
      Gedragsnorm ⟨⟨2, 41, .geen⟩, none, none⟩ (H2.art2_41_overtreding s)
  | art2_42_lid1 (s) :
      Gedragsnorm ⟨⟨2, 42, .geen⟩, some 1, none⟩ (H2.art2_42_lid1_verboden s)
  | art2_42_lid2 (s) :
      Gedragsnorm ⟨⟨2, 42, .geen⟩, some 2, none⟩ (H2.art2_42_lid2_verboden s)
  | art2_42_lid4 (v) :
      Gedragsnorm ⟨⟨2, 42, .geen⟩, some 4, none⟩ (H2.art2_42_lid4_overtreding v)
  | art2_42_lid6 (g) :
      Gedragsnorm ⟨⟨2, 42, .geen⟩, some 6, none⟩ (H2.art2_42_lid6_verboden g)
  | art2_43 (s) :
      Gedragsnorm ⟨⟨2, 43, .geen⟩, none, none⟩ (H2.art2_43_overtreding s)
  | art2_44 (s) :
      Gedragsnorm ⟨⟨2, 44, .geen⟩, none, none⟩ (H2.art2_44_overtreding s)
  | art2_44a (s) :
      Gedragsnorm ⟨⟨2, 44, .a⟩, none, none⟩ (H2.art2_44a_overtreding s)
  | art2_45 (s) :
      Gedragsnorm ⟨⟨2, 45, .geen⟩, none, none⟩ (H2.art2_45_overtreding s)
  | art2_46 (s) :
      Gedragsnorm ⟨⟨2, 46, .geen⟩, none, none⟩ (H2.art2_46_overtreding s)
  | art2_47 (s) :
      Gedragsnorm ⟨⟨2, 47, .geen⟩, none, none⟩ (H2.art2_47_overtreding s)
  | art2_48 (s) :
      Gedragsnorm ⟨⟨2, 48, .geen⟩, none, none⟩ (H2.art2_48_overtreding s)
  | art2_48a_lid1 (s) :
      Gedragsnorm ⟨⟨2, 48, .a⟩, some 1, none⟩ (H2.art2_48a_lid1_verboden s)
  | art2_48a_lid2 (besluiten s) :
      Gedragsnorm ⟨⟨2, 48, .a⟩, some 2, none⟩ (H2.art2_48a_lid2_verboden besluiten s)
  | art2_49 (g redelijkDoel) :
      Gedragsnorm ⟨⟨2, 49, .geen⟩, none, none⟩ (H2.art2_49_overtreding g redelijkDoel)
  | art2_50 (s) :
      Gedragsnorm ⟨⟨2, 50, .geen⟩, none, none⟩ (H2.art2_50_overtreding s)
  | art2_50a (s) :
      Gedragsnorm ⟨⟨2, 50, .a⟩, none, none⟩ (H2.art2_50a_overtreding s)
  | art2_51 (s) :
      Gedragsnorm ⟨⟨2, 51, .geen⟩, none, none⟩ (H2.art2_51_overtreding s)
  | art2_52 (besluiten s) :
      Gedragsnorm ⟨⟨2, 52, .geen⟩, none, none⟩ (H2.art2_52_overtreding besluiten s)
  | art2_53 (s) :
      Gedragsnorm ⟨⟨2, 53, .geen⟩, none, none⟩ (H2.art2_53_overtreding s)
  | art2_57_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨2, 57, .geen⟩, some 1, none⟩ (H2.art2_57_overtreding besluiten s)
  | art2_58 (s verwijderd) :
      Gedragsnorm ⟨⟨2, 58, .geen⟩, none, none⟩ (H2.art2_58_overtreding s verwijderd)
  | art2_59 (s) :
      Gedragsnorm ⟨⟨2, 59, .geen⟩, none, none⟩ (H2.art2_59_overtreding s)
  | art2_60_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨2, 60, .geen⟩, some 1, none⟩ (H2.art2_60_overtreding besluiten s)
  | art2_62 (s) :
      Gedragsnorm ⟨⟨2, 62, .geen⟩, none, none⟩ (H2.art2_62_overtreding s)
  | art2_63 (recht ms uitvliegen d) :
      Gedragsnorm ⟨⟨2, 63, .geen⟩, none, none⟩ (H2.art2_63_overtreding recht ms uitvliegen d)
  | art2_64 (s) :
      Gedragsnorm ⟨⟨2, 64, .geen⟩, none, none⟩ (H2.art2_64_overtreding s)
  | art2_67 (s) :
      Gedragsnorm ⟨⟨2, 67, .geen⟩, none, none⟩ (H2.art2_67_overtreding s)
  | art2_68 (s) :
      Gedragsnorm ⟨⟨2, 68, .geen⟩, none, none⟩ (H2.art2_68_overtreding s)
  | art2_72 (s) :
      Gedragsnorm ⟨⟨2, 72, .geen⟩, none, none⟩ (H2.art2_72_overtreding s)
  | art2_73_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨2, 73, .geen⟩, some 1, none⟩ (H2.art2_73_lid1_verboden besluiten s)
  | art2_73_lid2 (s) :
      Gedragsnorm ⟨⟨2, 73, .geen⟩, some 2, none⟩ (H2.art2_73_lid2_verboden s)
  | art2_73a (s) :
      Gedragsnorm ⟨⟨2, 73, .a⟩, none, none⟩ (H2.art2_73a_overtreding s)
  | art2_73b (s) :
      Gedragsnorm ⟨⟨2, 73, .b⟩, none, none⟩ (H2.art2_73b_overtreding s)
  | art2_74 (s) :
      Gedragsnorm ⟨⟨2, 74, .geen⟩, none, none⟩ (H2.art2_74_overtreding s)
  | art2_74a (s) :
      Gedragsnorm ⟨⟨2, 74, .a⟩, none, none⟩ (H2.art2_74a_overtreding s)
  | art2_74b (besluiten s bevelVan opgevolgd) :
      Gedragsnorm ⟨⟨2, 74, .b⟩, none, none⟩ (H2.art2_74b_overtreding besluiten s bevelVan opgevolgd)
  | art2_74c_lid3 (b vertrokken inGebied) :
      Gedragsnorm ⟨⟨2, 74, .c⟩, some 3, none⟩ (H2.art2_74c_lid3_overtreding b vertrokken inGebied)
  | art2_78 (b p inDeel t ontheffing) :
      Gedragsnorm ⟨⟨2, 78, .geen⟩, none, none⟩ (H2.art2_78_overtreding b p inDeel t ontheffing)
  | art2_79_lid1 (s) :
      Gedragsnorm ⟨⟨2, 79, .geen⟩, some 1, none⟩ (H2.art2_79_lid1_overtreding s)
  | art3_3_lid1 (vs u t) :
      Gedragsnorm ⟨⟨3, 3, .geen⟩, some 1, none⟩ (H3.art3_3_lid1_overtreding vs u t)
  | art3_8_lid2 (v binnen buiten) :
      Gedragsnorm ⟨⟨3, 8, .geen⟩, some 2, none⟩ (¬ H3.art3_8_lid2_nageleefd v binnen buiten)
  | art3_8a_lid3 (s t aanbrengen blijven) :
      Gedragsnorm ⟨⟨3, 8, .a⟩, some 3, none⟩ (H3.art3_8a_lid3_overtreding s t aanbrengen blijven)
  | art3_8a_lid4 (s r a laatToe laatVerblijven) :
      Gedragsnorm ⟨⟨3, 8, .a⟩, some 4, none⟩ (H3.art3_8a_lid4_overtreding s r a laatToe laatVerblijven)
  | art3_8a_lid5 (s r a) :
      Gedragsnorm ⟨⟨3, 8, .a⟩, some 5, none⟩ (H3.art3_8a_lid5_overtreding s r a)
  | art3_10 (v feitelijk gemeld) :
      Gedragsnorm ⟨⟨3, 10, .geen⟩, none, none⟩ (H3.art3_10_overtreding v feitelijk gemeld)
  | art3_12_lid1_geopend (r rooster t geopend) :
      Gedragsnorm ⟨⟨3, 12, .geen⟩, some 1, none⟩
        (H3.art3_12_lid1_geopend_overtreding r rooster t geopend)
  | art3_12_lid1 (r rooster a laatToe laatVerblijven) :
      Gedragsnorm ⟨⟨3, 12, .geen⟩, some 1, none⟩
        (H3.art3_12_lid1_overtreding r rooster a laatToe laatVerblijven)
  | art3_12_lid2 (r rooster a) :
      Gedragsnorm ⟨⟨3, 12, .geen⟩, some 2, none⟩ (H3.art3_12_lid2_overtreding r rooster a)
  | art3_12_lid3 (r geboren op laatToe laatVerblijven) :
      Gedragsnorm ⟨⟨3, 12, .geen⟩, some 3, none⟩
        (H3.art3_12_lid3_overtreding r geboren op laatToe laatVerblijven)
  | art3_13 (ad a gegevens) :
      Gedragsnorm ⟨⟨3, 13, .geen⟩, none, none⟩ (H3.art3_13_overtreding ad a gegevens)
  | art3_14_lid1 (laatWerken w op) :
      Gedragsnorm ⟨⟨3, 14, .geen⟩, some 1, none⟩ (H3.art3_14_lid1_overtreding laatWerken w op)
  | art3_14_lid2 (vs exploitant t) :
      Gedragsnorm ⟨⟨3, 14, .geen⟩, some 2, none⟩ (H3.art3_14_lid2_overtreding vs exploitant t)
  | art3_15 (f a inrichting) :
      Gedragsnorm ⟨⟨3, 15, .geen⟩, none, none⟩ (¬ H3.art3_15_nageleefd f a inrichting)
  | art3_17_lid1 (uitgeoefend exploitant beheerder) :
      Gedragsnorm ⟨⟨3, 17, .geen⟩, some 1, none⟩
        (H3.art3_17_lid1_overtreding uitgeoefend exploitant beheerder)
  | art3_17_lid2 (f op) :
      Gedragsnorm ⟨⟨3, 17, .geen⟩, some 2, none⟩ (¬ H3.art3_17_lid2_nageleefd f op)
  | art3_18 (g) :
      Gedragsnorm ⟨⟨3, 18, .geen⟩, none, none⟩ (H3.art3_18_overtreding g)
  | art3_19 (vs t g) :
      Gedragsnorm ⟨⟨3, 19, .geen⟩, none, none⟩ (H3.art3_19_overtreding vs t g)
  | art3_21_lid1 (vs t g) :
      Gedragsnorm ⟨⟨3, 21, .geen⟩, some 1, none⟩ (H3.art3_21_lid1_overtreding vs t g)
  | art3_21_lid2 (vs t g) :
      Gedragsnorm ⟨⟨3, 21, .geen⟩, some 2, none⟩ (H3.art3_21_lid2_overtreding vs t g)
  | art3_22_lid1 (z p zaak h inOfOp openlijk materiaal bekend op uiting) :
      Gedragsnorm ⟨⟨3, 22, .geen⟩, some 1, none⟩
        (H3.art3_22_overtreding (Persoon := Nat) (Zaak := Nat) z p zaak h inOfOp openlijk materiaal bekend op uiting)
  | art4_2_lid6 (i l t aanwijzingen meldingen bebouwd muziek grootheid punt hoogte meting) :
      Gedragsnorm ⟨⟨4, 2, .geen⟩, some 6, none⟩
        (collectieveNormOverschreden i l t aanwijzingen meldingen bebouwd muziek grootheid punt hoogte meting)
  | art4_3_lid6 (i kennisgevingen aanvang) :
      Gedragsnorm ⟨⟨4, 3, .geen⟩, some 6, none⟩ (¬ H4.art4_3_lid6_nageleefd i kennisgevingen aanvang)
  | art4_3_lid7 (i l t aanwijzingen meldingen bebouwd muziek grootheid punt hoogte meting) :
      Gedragsnorm ⟨⟨4, 3, .geen⟩, some 7, none⟩
        (incidenteleNormOverschreden i l t aanwijzingen meldingen bebouwd muziek grootheid punt hoogte meting)
  | art4_3_lid10 (i muziek open_ doorlaten) :
      Gedragsnorm ⟨⟨4, 3, .geen⟩, some 10, none⟩ (H4.art4_3_lid10_overtreding i muziek open_ doorlaten)
  | art4_5_lid1 (i l t aanwijzingen meldingen bebouwd muziek grootheid punt hoogte meting) :
      Gedragsnorm ⟨⟨4, 5, .geen⟩, some 1, none⟩
        (onversterkteNormOverschreden i l t aanwijzingen meldingen bebouwd muziek grootheid punt hoogte meting)
  | art4_6_lid1 (s) :
      Gedragsnorm ⟨⟨4, 6, .geen⟩, some 1, none⟩ (H4.art4_6_overtreding s)
  | art4_6a (b zorg h a) :
      Gedragsnorm ⟨⟨4, 6, .a⟩, none, none⟩ (H4.art4_6a_overtreding b zorg h a)
  | art4_6b (v h a) :
      Gedragsnorm ⟨⟨4, 6, .b⟩, none, none⟩ (H4.art4_6b_overtreding v h a)
  | art4_6c (v laden h ontheffing) :
      Gedragsnorm ⟨⟨4, 6, .c⟩, none, none⟩ (H4.art4_6c_overtreding v laden h ontheffing)
  | art4_7 (aanwijzingen p l stilstand voorwerp t) :
      Gedragsnorm ⟨⟨4, 7, .geen⟩, none, none⟩
        (H4.art4_7_overtreding aanwijzingen p l stilstand voorwerp t)
  | art4_8 (p doet toilet) :
      Gedragsnorm ⟨⟨4, 8, .geen⟩, none, none⟩ (H4.art4_8_overtreding p doet toilet)
  | art4_9 (o in_ gevaar gezondheid hinder) :
      Gedragsnorm ⟨⟨4, 9, .geen⟩, none, none⟩
        (H4.art4_9_verbodenToestand o in_ gevaar gezondheid hinder)
  | art4_9a (s) :
      Gedragsnorm ⟨⟨4, 9, .a⟩, none, none⟩ (H4.art4_9a_overtreding s)
  | art4_9b_lid1 (warmeLuchtTelt s) :
      Gedragsnorm ⟨⟨4, 9, .b⟩, some 1, none⟩ (H4.art4_9b_overtreding warmeLuchtTelt s)
  | art4_11_lid1 (s) :
      Gedragsnorm ⟨⟨4, 11, .geen⟩, some 1, none⟩ (H4.art4_11_overtreding s)
  | art4_13_lid1 (s) :
      Gedragsnorm ⟨⟨4, 13, .geen⟩, some 1, none⟩ (H4.art4_13_overtreding s)
  | art4_15_lid1 (lezing reclame zaak opschrift gevaar hinder licht) :
      Gedragsnorm ⟨⟨4, 15, .geen⟩, some 1, none⟩
        (H4.art4_15_overtreding lezing reclame zaak opschrift gevaar hinder licht)
  | art4_18_lid1 (s) :
      Gedragsnorm ⟨⟨4, 18, .geen⟩, some 1, none⟩ (H4.art4_18_overtreding s)
  | art5_2 (p vs werkplaats o1 o2) :
      Gedragsnorm ⟨⟨5, 2, .geen⟩, none, none⟩ (H5.art5_2_overtreding p vs werkplaats o1 o2)
  | art5_3_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨5, 3, .geen⟩, some 1, none⟩ (H5.art5_3_overtreding besluiten s)
  | art5_4 (l s) :
      Gedragsnorm ⟨⟨5, 4, .geen⟩, none, none⟩ (H5.art5_4_overtreding l s)
  | art5_5 (s) :
      Gedragsnorm ⟨⟨5, 5, .geen⟩, none, none⟩ (H5.art5_5_overtreding s)
  | art5_6_lid1_a (l s) :
      Gedragsnorm ⟨⟨5, 6, .geen⟩, some 1, none⟩ (H5.art5_6_lid1a_verboden l s)
  | art5_6_lid1_b (besluiten s) :
      Gedragsnorm ⟨⟨5, 6, .geen⟩, some 1, none⟩ (H5.art5_6_lid1b_verboden besluiten s)
  | art5_7_lid1 (s) :
      Gedragsnorm ⟨⟨5, 7, .geen⟩, some 1, none⟩ (H5.art5_7_overtreding s)
  | art5_8_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨5, 8, .geen⟩, some 1, none⟩ (H5.art5_8_lid1_verboden besluiten s)
  | art5_8_lid2 (l s) :
      Gedragsnorm ⟨⟨5, 8, .geen⟩, some 2, none⟩ (H5.art5_8_lid2_verboden l s)
  | art5_8a (s) :
      Gedragsnorm ⟨⟨5, 8, .a⟩, none, none⟩ (H5.art5_8a_overtreding s)
  | art5_9_lid1 (s) :
      Gedragsnorm ⟨⟨5, 9, .geen⟩, some 1, none⟩ (H5.art5_9_overtreding s)
  | art5_10_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨5, 10, .geen⟩, some 1, none⟩ (H5.art5_10_overtreding besluiten s)
  | art5_11_lid1 (s) :
      Gedragsnorm ⟨⟨5, 11, .geen⟩, some 1, none⟩ (H5.art5_11_overtreding s)
  | art5_12_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨5, 12, .geen⟩, some 1, none⟩ (H5.art5_12_lid1_overtreding besluiten s)
  | art5_12_lid2 (l besluiten s) :
      Gedragsnorm ⟨⟨5, 12, .geen⟩, some 2, none⟩ (H5.art5_12_lid2_overtreding l besluiten s)
  | art5_13 (i) :
      Gedragsnorm ⟨⟨5, 13, .geen⟩, none, none⟩ (H5.art5_13_overtreding i)
  | art5_15_lid1 (s) :
      Gedragsnorm ⟨⟨5, 15, .geen⟩, some 1, none⟩ (H5.art5_15_overtreding s)
  | art5_18_lid1 (a neemtIn vergunning b) :
      Gedragsnorm ⟨⟨5, 18, .geen⟩, some 1, none⟩ (H5.art5_18_lid1_overtreding a neemtIn vergunning b)
  | art5_19 (a rechten p perceel vergunning staatToe) :
      Gedragsnorm ⟨⟨5, 19, .geen⟩, none, none⟩
        (H5.art5_19_overtreding (Persoon := Nat) (Perceel := Nat) a rechten p perceel vergunning staatToe)
  | art5_23_lid1 (op a r organiseert vergunning) :
      Gedragsnorm ⟨⟨5, 23, .geen⟩, some 1, none⟩ (H5.art5_23_overtreding op a r organiseert vergunning)
  | art5_24_lid1 (s) :
      Gedragsnorm ⟨⟨5, 24, .geen⟩, some 1, none⟩ (H5.art5_24_lid1_overtreding s)
  | art5_24_lid2 (p melding) :
      Gedragsnorm ⟨⟨5, 24, .geen⟩, some 2, none⟩ (¬ H5.art5_24_meldplichtNageleefd p melding)
  | art5_25_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨5, 25, .geen⟩, some 1, none⟩ (H5.art5_25_lid1_overtreding besluiten s)
  | art5_25_lid5 (rechten p vaartuig opgevolgd) :
      Gedragsnorm ⟨⟨5, 25, .geen⟩, some 5, none⟩
        (H5.art5_25_lid5_overtreding (Persoon := Nat) (Vaartuig := Nat) rechten p vaartuig opgevolgd)
  | art5_28 (s) :
      Gedragsnorm ⟨⟨5, 28, .geen⟩, none, none⟩ (H5.art5_28_overtreding s)
  | art5_29 (middel anderDoel ongeschikt) :
      Gedragsnorm ⟨⟨5, 29, .geen⟩, none, none⟩ (H5.art5_29_overtreding middel anderDoel ongeschikt)
  | art5_30 (s) :
      Gedragsnorm ⟨⟨5, 30, .geen⟩, none, none⟩ (H5.art5_30_overtreding s)
  | art5_31_lid1 (s) :
      Gedragsnorm ⟨⟨5, 31, .geen⟩, some 1, none⟩ (H5.art5_31_lid1_overtreding s)
  | art5_31_lid2 (s) :
      Gedragsnorm ⟨⟨5, 31, .geen⟩, some 2, none⟩ (H5.art5_31_lid2_overtreding s)
  | art5_32_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨5, 32, .geen⟩, some 1, none⟩ (H5.art5_32_overtreding besluiten s)
  | art5_33_lid1 (besluiten s) :
      Gedragsnorm ⟨⟨5, 33, .geen⟩, some 1, none⟩ (H5.art5_33_overtreding besluiten s)
  | art5_34_lid1 (s) :
      Gedragsnorm ⟨⟨5, 34, .geen⟩, some 1, none⟩ (H5.art5_34_overtreding s)
  | art5_36 (besluiten s p l dag ontheffing) :
      Gedragsnorm ⟨⟨5, 36, .geen⟩, none, none⟩ (H5.art5_36_overtreding besluiten s p l dag ontheffing)
  | art5_37 (s hinder) :
      Gedragsnorm ⟨⟨5, 37, .geen⟩, none, none⟩ (H5.art5_37_overtreding s hinder)

open Lean Meta Elab Term in
/-- De artikelen waarvoor `Gedragsnorm` een norm bevat, afgelezen uit de constructoren. -/
elab "gedragsnormartikelen%" : term => do
  let some (.inductInfo info) := (← getEnv).find? ``Gedragsnorm | throwError "geen inductief type"
  let arts ← info.ctors.mapM fun c => do
    forallTelescopeReducing (← getConstInfo c).type fun _ b => do
      whnfR (← mkAppM ``Verwijzing.art #[b.getAppArgs[0]!])
  instantiateMVars (← mkListLit (mkConst ``ArtId) arts)

/-- De artikelen met een gedragsnorm, elk één keer. -/
def gedragsnormartikelen : List ArtId := (gedragsnormartikelen%).eraseDups

end Wetgeving.APVNissewaard2020.H6
